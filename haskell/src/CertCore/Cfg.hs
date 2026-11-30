{-# LANGUAGE OverloadedStrings #-}

module CertCore.Cfg
  ( Atomic (..)
  , Instr (..)
  , CFG (..)
  , EdgeCmd (..)
  , Edge (..)
  , compileProgram
  , instrAt
  , edges
  , outgoing
  , transferEdge
  , analyze
  , analyzeLabeled
  , programVars
  ) where

import CertCore.Ast
import CertCore.Transfer
import Data.List (nub, sort)
import qualified Data.Map.Strict as M
import Data.Text (Text)

data Atomic
  = ASkip
  | AAssign Text Expr
  | AStore Integer Expr Expr
  | AAssert BExp
  deriving (Eq, Show)

data Instr
  = AtomicInstr Atomic Integer
  | Branch BExp Integer Integer
  deriving (Eq, Show)

data CFG = CFG
  { cfgEntry :: Integer
  , cfgInstrs :: M.Map Integer Instr
  , cfgSize :: Int
  }
  deriving (Eq, Show)

data EdgeCmd
  = EAtomic Atomic
  | EAssume BExp Bool
  deriving (Eq, Show)

data Edge = Edge
  { edgeSrc :: Integer
  , edgeCmd :: EdgeCmd
  , edgeDst :: Integer
  }
  deriving (Eq, Show)

-- | The first point executed by a command.
cmdEntry :: Cmd -> Integer
cmdEntry c =
  case c of
    Skip p -> p
    Assign p _ _ -> p
    Store p _ _ _ -> p
    Assert p _ -> p
    Ite p _ _ _ -> p
    While p _ _ -> p
    Seq a _ -> cmdEntry a

cmdMax :: Cmd -> Integer
cmdMax c =
  case c of
    Skip p -> p
    Assign p _ _ -> p
    Store p _ _ _ -> p
    Assert p _ -> p
    Ite p _ t e -> maximum [p, cmdMax t, cmdMax e]
    While p _ b -> max p (cmdMax b)
    Seq a b -> max (cmdMax a) (cmdMax b)

-- | Lower the structured AST exactly like Lean's Cmd.compile.
compileCmd :: Cmd -> Integer -> M.Map Integer Instr -> M.Map Integer Instr
compileCmd c k instrs =
  case c of
    Skip p -> M.insert p (AtomicInstr ASkip k) instrs
    Assign p x e -> M.insert p (AtomicInstr (AAssign x e) k) instrs
    Store p a i v -> M.insert p (AtomicInstr (AStore a i v) k) instrs
    Assert p b -> M.insert p (AtomicInstr (AAssert b) k) instrs
    Ite p b t e ->
      let withBranch = M.insert p (Branch b (cmdEntry t) (cmdEntry e)) instrs
          withElse = compileCmd e k withBranch
       in compileCmd t k withElse
    While p b body ->
      let withBranch = M.insert p (Branch b (cmdEntry body) k) instrs
       in compileCmd body p withBranch
    Seq a b ->
      let withSecond = compileCmd b k instrs
       in compileCmd a (cmdEntry b) withSecond

compileProgram :: Program -> CFG
compileProgram p =
  let halt = cmdMax (programBody p) + 1
      seed = M.fromList [(i, AtomicInstr ASkip halt) | i <- [0 .. halt]]
   in CFG (cmdEntry (programBody p)) (compileCmd (programBody p) halt seed) (fromInteger halt + 1)

instrAt :: CFG -> Integer -> Maybe Instr
instrAt cfg p = M.lookup p (cfgInstrs cfg)

edges :: CFG -> [Edge]
edges cfg =
  concat
    [ let p = toInteger q
       in case instrAt cfg p of
            Nothing -> []
            Just i -> outgoing i p
    | q <- [0 .. cfgMaxPoint cfg]
    ]
  where
    cfgMaxPoint c = cfgSize c - 1

outgoing :: Instr -> Integer -> [Edge]
outgoing i p =
  case i of
    AtomicInstr a next -> [Edge p (EAtomic a) next]
    Branch b t e -> [Edge p (EAssume b True) t, Edge p (EAssume b False) e]

transferEdge :: (Int -> Int) -> [Text] -> [Int] -> EdgeCmd -> Abs -> Abs
transferEdge lengths vars arrays ec abs =
  case ec of
    EAtomic ASkip -> abs
    EAtomic (AAssign x e) -> assignAbsOn lengths vars arrays abs x e
    EAtomic (AStore a _ _) -> storeAbsOn arrays abs a
    EAtomic (AAssert _) -> abs
    EAssume b positive -> refineAbs vars abs b positive

-- | Worklist fixpoint. The fuel bound is a temporary safeguard until M5.4
-- widening; exceeding it is reported rather than silently returning a wrong
-- fixpoint.
analyze :: (Int -> Int) -> [Text] -> [Int] -> Int -> Program -> Either String (M.Map Integer Abs)
analyze lengths vars arrays fuel p =
  let cfg = compileProgram p
      start = initAbs vars arrays
      go n states work
        | n <= 0 = Left "worklist fuel exhausted (M5.4 widening required)"
        | otherwise =
            case work of
              [] -> Right states
              q : rest ->
                case M.lookup q states of
                  Nothing -> go n states rest
                  Just st ->
                    let step (states', work') edge =
                          let dst = edgeDst edge
                              new = transferEdge lengths vars arrays (edgeCmd edge) st
                           in case M.lookup dst states' of
                                Nothing -> (M.insert dst new states', work' ++ [dst])
                                Just old ->
                                  let merged = if dst <= q then widenAbs old new else joinAbs old new
                                   in if bleAbs vars arrays merged old
                                        then (states', work')
                                        else (M.insert dst merged states', work' ++ [dst])
                        outs = outgoingFrom cfg q
                        (states', work') = foldl step (states, rest) outs
                     in go (n - 1) states' work'
   in go fuel (M.singleton (cfgEntry cfg) start) [cfgEntry cfg]
  where
    outgoingFrom cfg q =
      case instrAt cfg q of
        Nothing -> []
        Just i -> outgoing i q

-- | Label-aware worklist. States are keyed by @(point,label)@; a branch edge
-- selects the successor label and the map is joined only for the same label.
-- Missing keys are unreachable labels and are emitted as bot by the certificate
-- emitter.
analyzeLabeled ::
  (Int -> Int) -> [Text] -> [Int] -> Int -> Int -> Program ->
  Either String (M.Map (Integer, Int) Abs)
analyzeLabeled lengths vars arrays fuel depth p =
  let cfg = compileProgram p
      width = 2 ^ depth
      start = initAbs vars arrays
      nextLabel ec l =
        case ec of
          EAssume _ True -> (2 * l + 1) `mod` width
          EAssume _ False -> (2 * l) `mod` width
          EAtomic _ -> l
      go n states work
        | n <= 0 = Left "labeled worklist fuel exhausted"
        | otherwise =
            case work of
              [] -> Right states
              (q, l) : rest ->
                case M.lookup (q, l) states of
                  Nothing -> go n states rest
                  Just st ->
                    let step (states', work') edge =
                          let dst = edgeDst edge
                              l' = nextLabel (edgeCmd edge) l
                              key = (dst, l')
                              new = transferEdge lengths vars arrays (edgeCmd edge) st
                           in case M.lookup key states' of
                                Nothing -> (M.insert key new states', work' ++ [key])
                                Just old ->
                                  let merged = if dst <= q then widenAbs old new else joinAbs old new
                                   in if bleAbs vars arrays merged old
                                        then (states', work')
                                        else (M.insert key merged states', work' ++ [key])
                        outs = outgoingFrom cfg q
                        (states', work') = foldl step (states, rest) outs
                     in go (n - 1) states' work'
   in go fuel (M.singleton (cfgEntry cfg, 0) start) [(cfgEntry cfg, 0)]
  where
    outgoingFrom cfg q =
      case instrAt cfg q of
        Nothing -> []
        Just i -> outgoing i q

-- | Program variables in ascending order, without duplicates. This mirrors
-- CertJson.programVars for certificate emission.
programVars :: Program -> [Text]
programVars p = sort (nub (cmdVars (programBody p)))
  where
    exprVars e =
      case e of
        Const _ -> []
        Var x -> [x]
        Add a b -> exprVars a ++ exprVars b
        Sub a b -> exprVars a ++ exprVars b
        Mul a b -> exprVars a ++ exprVars b
        Div a b -> exprVars a ++ exprVars b
        Read _ i -> exprVars i
        Len _ -> []
    bVars b =
      case b of
        Cmp _ l r -> exprVars l ++ exprVars r
        Not x -> bVars x
        And l r -> bVars l ++ bVars r
        Or l r -> bVars l ++ bVars r
    cmdVars c =
      case c of
        Skip _ -> []
        Assign _ x e -> x : exprVars e
        Store _ _ i v -> exprVars i ++ exprVars v
        Assert _ b -> bVars b
        Ite _ b t e -> bVars b ++ cmdVars t ++ cmdVars e
        While _ b body -> bVars b ++ cmdVars body
        Seq a b -> cmdVars a ++ cmdVars b
