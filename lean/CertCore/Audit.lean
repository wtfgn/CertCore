import CertCore.Domain.IntervalInstance
import CertCore.Proofs
import CertCore.CertDecode
import CertCore.Product
import CertCore.Label
import CertCore.Instrumented
import CertCore.LabelProduct

/-!
# `CertCore.Audit` — trusted

The axiom-footprint audit (project plan D10, §14). Run with:

    lake env lean lean/CertCore/Audit.lean

Every line should be `[propext, Quot.sound]` or strictly smaller. `Classical.choice`
or `sorryAx` appearing is a failure: CI runs this script and fails on either.

M1 (semantics, T1/T2, the compiler/bridge), M2 (the interval domain and its T4
fields), F1 (the checker interface: `initOf`/`init_sound`,
`entails`/`entails_sound`, `P_step`), and M3.7 (`check_sound`) are all listed
below. M11.4 keeps this comparison as a CI gate.
-/

namespace CertCore

/-! ## M1: machine integers, semantics, CFG, edges -/

#print axioms I32.ofIntWrap_agrees
#print axioms varMem_sound
#print axioms CFG.step_det
#print axioms CFG.safe_iff
#print axioms CFG.safe_iff_exists
#print axioms Program.compile_wf
#print axioms Program.compileChecked_wf
#print axioms CFG.step_edge

/-! ## M2: interval values, T4a/T4b/top, arithmetic and arrays -/

#print axioms Interval.gamma_toInterval
#print axioms Interval.gamma_toInterval_iff
#print axioms Interval.ble_sound
#print axioms Interval.ble_complete
#print axioms Interval.exists_gamma
#print axioms Interval.join_sound
#print axioms Interval.top_sound
#print axioms Interval.add_sound
#print axioms Interval.sub_sound
#print axioms Interval.idxWithin_sound
#print axioms Interval.meet_sound
#print axioms Interval.singleton?_sound
#print axioms Interval.div_sound
#print axioms Interval.evalExprAbsOn_sound
#print axioms Interval.assignAbsOn_sound
#print axioms Interval.storeAbsOn_sound
#print axioms Interval.bleAbs_sound
#print axioms Interval.joinAbs_sound
#print axioms Interval.transferAbs_sound
#print axioms Interval.refineVar_sound
#print axioms Interval.refineAbs_sound

/-! ## F1: the checker interface -/

#print axioms Interval.addGuarded_sound
#print axioms Interval.subGuarded_sound
#print axioms Interval.evalExprGuarded_sound
#print axioms Interval.eqGuarded_sound
#print axioms Interval.ltGuarded_sound
#print axioms Interval.leGuarded_sound
#print axioms Interval.cmpGuarded_sound
#print axioms Interval.evalBGuarded_sound
#print axioms Interval.entailsAbs_sound
#print axioms Interval.initOf_sound
#print axioms Interval.POn_init
#print axioms Interval.POn_step
#print axioms Interval.intervalDomain

/-! ## M3.7: T5 checker soundness -/

#print axioms CFG.runEdges_run
#print axioms run_sound
#print axioms check_sound

/-! ## M6.2: T6 product soundness -/

#print axioms Product.product_ble_sound
#print axioms Product.product_transfer_sound
#print axioms Product.product_join_sound
#print axioms Product.productDomain

/-! ## M9.1: flat label carrier -/

#print axioms Flat.ble_sound
#print axioms Flat.labels_length

/-! ## M9.2: instrumented step -/

#print axioms stepSharp_sound
#print axioms stepSharp_complete
#print axioms stepSharp_none_iff
#print axioms label_sim
#print axioms label_sim_none
#print axioms encodeHistory_labelAfter_branch_true
#print axioms encodeHistory_labelAfter_branch_false
#print axioms encodeHistory_labelAfter_atomic
#print axioms nextLabel_lt

/-! ## M9.4: flat label product -/

#print axioms FlatDomain.domain
#print axioms FlatDomain.product

/-! ## M4.3: T10 decoder soundness -/

#print axioms CertDecode.decode_sound

end CertCore
