import CertCore.Domain

/-!
# `CertCore.Product` — product of two certificate domains (M6)

The product is built from **two `CertDomain` values**, not from two concrete
types. `Abs := A.Abs × B.Abs`; every operation is componentwise. The only
combination choice is `entails`, which is the OR of the component entailments:
the product's concretisation implies each component's, so either sound
component entailment is sound for the pair.

T6 is the set of `CertDomain` fields for the product. The generic checker is not
special-cased; `Check.lean` is untouched.
-/

namespace CertCore

namespace Product

def productDomain (A B : CertDomain) : CertDomain where
  P s := A.P s ∧ B.P s
  Abs := A.Abs × B.Abs
  gamma a s := A.gamma a.1 s ∧ B.gamma a.2 s
  ble a b := A.ble a.1 b.1 && B.ble a.2 b.2
  ble_sound := by
    intro a b s h hP hg
    have h' : A.ble a.1 b.1 = true ∧ B.ble a.2 b.2 = true := by
      simpa [Bool.and_eq_true] using h
    exact ⟨A.ble_sound h'.1 hP.1 hg.1, B.ble_sound h'.2 hP.2 hg.2⟩
  top := (A.top, B.top)
  top_sound := by
    intro s hP
    exact ⟨A.top_sound hP.1, B.top_sound hP.2⟩
  isBot a := A.isBot a.1 || B.isBot a.2
  isBot_sound := by
    intro a s h hg
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · exact A.isBot_sound h hg.1
    · exact B.isBot_sound h hg.2
  transfer c a := (A.transfer c a.1, B.transfer c a.2)
  transfer_sound := by
    intro c a s s' hP hg h hP'
    exact ⟨A.transfer_sound hP.1 hg.1 h hP'.1,
      B.transfer_sound hP.2 hg.2 h hP'.2⟩
  join a b := (A.join a.1 b.1, B.join a.2 b.2)
  join_sound := by
    intro a b s hP h
    rcases h with h | h
    · exact ⟨A.join_sound hP.1 (Or.inl h.1), B.join_sound hP.2 (Or.inl h.2)⟩
    · exact ⟨A.join_sound hP.1 (Or.inr h.1), B.join_sound hP.2 (Or.inr h.2)⟩
  P_step := by
    intro c s s' hP h
    exact ⟨A.P_step hP.1 h, B.P_step hP.2 h⟩
  initOf p := (A.initOf p, B.initOf p)
  init_sound := by
    intro p hP
    exact ⟨A.init_sound p hP.1, B.init_sound p hP.2⟩
  entails a b :=
    match b with
    | .and l r =>
        (A.entails a.1 l && B.entails a.2 r) ||
        (B.entails a.2 l && A.entails a.1 r) ||
        A.entails a.1 (.and l r) || B.entails a.2 (.and l r)
    | _ => A.entails a.1 b || B.entails a.2 b
  entails_sound := by
    intro a b s h hP hg
    cases b with
    | and l r =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ((⟨hA, hB⟩ | ⟨hB, hA⟩) | hA) | hB
        · have hl := A.entails_sound hA hP.1 hg.1
          have hr := B.entails_sound hB hP.2 hg.2
          simp [evalB, hl, hr]
        · have hl := B.entails_sound hB hP.2 hg.2
          have hr := A.entails_sound hA hP.1 hg.1
          simp [evalB, hl, hr]
        · exact A.entails_sound hA hP.1 hg.1
        · exact B.entails_sound hB hP.2 hg.2
    | cmp op l r =>
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact A.entails_sound h hP.1 hg.1
        · exact B.entails_sound h hP.2 hg.2
    | not x =>
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact A.entails_sound h hP.1 hg.1
        · exact B.entails_sound h hP.2 hg.2
    | or l r =>
        simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact A.entails_sound h hP.1 hg.1
        · exact B.entails_sound h hP.2 hg.2
/-- T6a: product inclusion is sound. -/
theorem product_ble_sound (A B : CertDomain) {a b : (productDomain A B).Abs}
    {s : State} (h : (productDomain A B).ble a b = true)
    (hP : (productDomain A B).P s) (hg : (productDomain A B).gamma a s) :
    (productDomain A B).gamma b s :=
  (productDomain A B).ble_sound h hP hg

/-- T6b: product transfer is sound. -/
theorem product_transfer_sound (A B : CertDomain) {c : EdgeCmd}
    {a : (productDomain A B).Abs} {s s' : State}
    (hP : (productDomain A B).P s)
    (hg : (productDomain A B).gamma a s)
    (h : EdgeCmd.exec c s = some s')
    (hP' : (productDomain A B).P s') :
    (productDomain A B).gamma ((productDomain A B).transfer c a) s' :=
  (productDomain A B).transfer_sound hP hg h hP'

/-- T6c: product join is sound. -/
theorem product_join_sound (A B : CertDomain) {a b : (productDomain A B).Abs}
    {s : State} (hP : (productDomain A B).P s)
    (h : (productDomain A B).gamma a s ∨ (productDomain A B).gamma b s) :
    (productDomain A B).gamma ((productDomain A B).join a b) s :=
  (productDomain A B).join_sound hP h

end Product

end CertCore
