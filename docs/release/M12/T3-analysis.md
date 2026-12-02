# T3 — trace soundness statement analysis

| | |
|---|---|
| Status | **resolved: edge-annotated `run_sound` proved** |
| Date | 2026-12-01 |
| Branch | `docs/paper` |
| Related | [`THEOREMS.md`](../../core/THEOREMS.md), [`M12-review.md`](../M12-review.md) |

## The plan’s statement

```text
run_sound : s ∈ γ a → run n s = some s' → s' ∈ γ (transferStar n a)
```

The checker’s `run` (`Semantics.lean`) is:

```lean
def run (cfg : CFG) : Nat → Point → State → Option (Point × State)
```

It returns only the final configuration. It does **not** return the edge
commands taken. `transferStar n a` therefore has no edge sequence to consume:
`n` alone does not identify whether a branch took the true or false edge.

## Why this is not just a missing lemma

`CFG.step_edge` is existential: every successful `step` has *some* edge with the
same effect. Two different edge sequences can lead to the same final
configuration, and `CFG.edges` lists both branch edges. A function
`transferStar : Nat → Abs → Abs` would have to choose among them without
inspecting the state, which is not sound.

T5’s `run_inv` avoids this by carrying the certificate’s current
`(point, label)` and state through the induction. It is not a standalone
`transferStar` theorem.

## Corrected formulation (recommended)

Add an edge-annotated run:

```lean
def runEdges (cfg : CFG) : Nat → Point → State →
    Option (List EdgeCmd × Point × State)
```

and prove:

```text
run_sound :
  runEdges cfg n p s = some (edges, q, s') →
  D.P s → D.gamma a s →
  D.gamma (transferStar D edges a) s'
```

This is a genuine trace-soundness theorem: `transferStar` consumes the recorded
edges, and `D.transfer_sound` + `D.P_step` provide the induction step. The
projection theorem `CFG.runEdges_run` recovers the ordinary `run` result.

This changes T3’s statement (from `run n` to `runEdges`). That is preferable to
claiming T3 by substituting `run_inv`, which has a different type and purpose.

## Alternatives

1. **Edge-annotated T3** (recommended): new `runEdges`/`transferStar`; prove the
   trace theorem; document the changed statement.
2. **Amend the DoD**: mark T3 post-month, as the project already did for T7,
   and state that `run_inv` is the checker’s internal trace invariant, not T3.
3. **Do not** define `transferStar` from `n` alone; it would be unsound or would
   silently choose one branch.

## Resolution

Implemented and proved:

- `Semantics.stepEdge` and `CFG.runEdges` record the `EdgeCmd` list;
- `CFG.runEdges_run` projects `runEdges` to ordinary `run`;
- `Proofs.run_sound` proves `D.P` and `D.gamma` preservation over
  `transferStar D edges a`;
- `#print axioms run_sound` and `runEdges_run` are `[propext, Quot.sound]`.

The edge-annotated statement is now T3’s statement in `THEOREMS.md`. This does
not close T8, which remains open.
