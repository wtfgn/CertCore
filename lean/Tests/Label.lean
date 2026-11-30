import CertCore.Label

open CertCore

/-! M9.1: finite flat labels and equality-based inclusion. -/

#guard Flat.ble (0 : Flat 3) 0
#guard !(Flat.ble (0 : Flat 3) 1)
#guard Flat.ble (2 : Flat 3) 2
#guard (Flat.labels 4).length = 4
#guard (Flat.labels 0).length = 0
#guard (Flat.labels 3).map Fin.val = [0, 1, 2]

example {K : Nat} (a b : Flat K) (h : Flat.ble a b = true) : a = b :=
  Flat.ble_sound h

example (K : Nat) : (Flat.labels K).length = K :=
  Flat.labels_length K
