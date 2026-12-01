import CertCore.Label
import CertCore.Product

/-!
# `CertCore.LabelProduct` — `D × Flat(K)` (M9.4)

The flat component is a finite label carrier with a top `none` (the certificate's
missing-cell top). It is a **bookkeeping** domain: `gamma` is `True`, so a label
does not constrain the concrete state. `D × Flat(K)` is the M6 product of a real
state domain with this carrier.

This is the kernel-level instance. The checker already iterates certificate
labels, but it currently uses the same label at an edge's source and target;
routing a branch outcome to a successor label is the M9.5 driver/checker
integration, not a new `CertDomain` proof.
-/

namespace CertCore

namespace FlatDomain

/-- Finite flat labels with an explicit top (`none`). -/
abbrev Abs (K : Nat) := Option (Flat K)

/-- Flat inclusion: equal labels, with `none` as top. -/
def ble {K : Nat} : Abs K → Abs K → Bool
  | none, none => true
  | some a, some b => Flat.ble a b
  | some _, none => true
  | none, some _ => false

/-- Join: unequal concrete labels join to top. -/
def join {K : Nat} : Abs K → Abs K → Abs K
  | some a, some b => if Flat.ble a b then some a else if Flat.ble b a then some b else none
  | _, _ => none

/-- A label does not constrain the concrete state. -/
def gamma {K : Nat} (_a : Abs K) (_s : State) : Prop := True

/-- The flat component proves no safety predicate by itself. -/
def entails {K : Nat} (_a : Abs K) (_b : BExp) : Bool := false

/-- The flat label domain. `P` is unconstrained; the real invariant lives in the
other component of the product. -/
def domain (K : Nat) : CertDomain where
  P _ := True
  Abs := Abs K
  gamma := gamma
  ble := ble
  ble_sound := by
    intro a b s _ _
    simp [gamma]
  top := none
  top_sound := by
    intro s _
    simp [gamma]
  isBot _ := false
  isBot_sound := by
    intro a s h _
    simp at h
  transfer _ a := a
  transfer_sound := by
    intro c a s s' _ _ _ _
    simp [gamma]
  join := join
  join_sound := by
    intro a b s _ _
    simp [gamma]
  P_step := by
    intro c s s' _ _
    trivial
  initOf _ := none
  init_sound := by
    intro p _
    simp [gamma]
  entails := entails
  entails_sound := by
    intro a b s h _ _
    simp [entails] at h

/-- The label product `D × Flat(K)`, built only from M6's combinator. -/
def product (D : CertDomain) (K : Nat) : CertDomain :=
  Product.productDomain D (domain K)

end FlatDomain

end CertCore
