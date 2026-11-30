import CertCore.Domain

/-!
# `CertCore.Label` — finite flat label carrier (M9.1)

`Flat K` is the finite set of `K` labels. It is deliberately just a carrier and
an equality-based inclusion test: the certificate's missing cell is the top
element (v1's `⊤`), so the flat label domain does not itself need a top label.

M9.4 wraps this carrier in the label product; M9.2/M9.3 define how the label is
updated by the instrumented semantics.
-/

namespace CertCore

/-- `K` flat labels. `Fin K` makes the set finite and decidable. -/
abbrev Flat (K : Nat) := Fin K

namespace Flat

/-- Flat inclusion is equality. -/
def ble {K : Nat} (a b : Flat K) : Bool := a.val == b.val

theorem ble_eq {K : Nat} (a b : Flat K) : ble a b = true ↔ a = b := by
  constructor
  · intro h
    exact Fin.ext (Nat.eq_of_beq_eq_true h)
  · intro h
    rw [h]
    exact Nat.beq_refl _

theorem ble_sound {K : Nat} {a b : Flat K} (h : ble a b = true) : a = b :=
  (ble_eq a b).mp h

theorem ble_refl {K : Nat} (a : Flat K) : ble a a = true :=
  Nat.beq_refl _

theorem ble_antisymm {K : Nat} {a b : Flat K}
    (h : ble a b = true) : a = b :=
  ble_sound h

/-- All labels, in index order. -/
def labels (K : Nat) : List (Flat K) := List.finRange K

theorem labels_length (K : Nat) : (labels K).length = K := by
  simp [labels]

end Flat

end CertCore
