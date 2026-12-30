module

public import PeakReview.Proofs.Edge16S106.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,312 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_46 : Block.ok 16 data23_46 :=
  Block.pass (b := (Block.add (Block.part data24_47 3089 930) (Block.part data24_48 0 3598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_47 3089 930 (by decide +kernel)) (Block.ok.part holds24_48 0 3598 (by decide +kernel)))

theorem holds23_45 : Block.ok 16 data23_45 :=
  Block.pass (b := (Block.add (Block.part data24_46 2668 1351) (Block.part data24_47 0 3089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_46 2668 1351 (by decide +kernel)) (Block.ok.part holds24_47 0 3089 (by decide +kernel)))

theorem holds23_44 : Block.ok 16 data23_44 :=
  Block.pass (b := (Block.add (Block.part data24_45 2157 1861) (Block.part data24_46 0 2668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_45 2157 1861 (by decide +kernel)) (Block.ok.part holds24_46 0 2668 (by decide +kernel)))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part data24_44 1750 2269) (Block.part data24_45 0 2157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_44 1750 2269 (by decide +kernel)) (Block.ok.part holds24_45 0 2157 (by decide +kernel)))

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part data24_43 1387 2632) (Block.part data24_44 0 1750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_43 1387 2632 (by decide +kernel)) (Block.ok.part holds24_44 0 1750 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part data24_42 866 3153) (Block.part data24_43 0 1387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_42 866 3153 (by decide +kernel)) (Block.ok.part holds24_43 0 1387 (by decide +kernel)))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_41 270 3749) (Block.part data24_42 0 866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_41 270 3749 (by decide +kernel)) (Block.ok.part holds24_42 0 866 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_39 3861 157) (Block.add data24_40 (Block.part data24_41 0 270)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 3861 157 (by decide +kernel)) (Block.ok.add holds24_40 (Block.ok.part holds24_41 0 270 (by decide +kernel))))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_38 3406 613) (Block.part data24_39 0 3861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 3406 613 (by decide +kernel)) (Block.ok.part holds24_39 0 3861 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_37 2999 1020) (Block.part data24_38 0 3406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 2999 1020 (by decide +kernel)) (Block.ok.part holds24_38 0 3406 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_36 2462 1557) (Block.part data24_37 0 2999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 2462 1557 (by decide +kernel)) (Block.ok.part holds24_37 0 2999 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_35 2102 1917) (Block.part data24_36 0 2462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 2102 1917 (by decide +kernel)) (Block.ok.part holds24_36 0 2462 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_34 1824 2194) (Block.part data24_35 0 2102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 1824 2194 (by decide +kernel)) (Block.ok.part holds24_35 0 2102 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_33 1301 2718) (Block.part data24_34 0 1824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 1301 2718 (by decide +kernel)) (Block.ok.part holds24_34 0 1824 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_32 981 3038) (Block.part data24_33 0 1301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 981 3038 (by decide +kernel)) (Block.ok.part holds24_33 0 1301 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_31 580 3439) (Block.part data24_32 0 981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 580 3439 (by decide +kernel)) (Block.ok.part holds24_32 0 981 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_30 188 3831) (Block.part data24_31 0 580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 188 3831 (by decide +kernel)) (Block.ok.part holds24_31 0 580 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_28 3896 122) (Block.add data24_29 (Block.part data24_30 0 188)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 3896 122 (by decide +kernel)) (Block.ok.add holds24_29 (Block.ok.part holds24_30 0 188 (by decide +kernel))))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_27 3523 496) (Block.part data24_28 0 3896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 3523 496 (by decide +kernel)) (Block.ok.part holds24_28 0 3896 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_26 3069 950) (Block.part data24_27 0 3523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 3069 950 (by decide +kernel)) (Block.ok.part holds24_27 0 3523 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_25 2642 1377) (Block.part data24_26 0 3069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 2642 1377 (by decide +kernel)) (Block.ok.part holds24_26 0 3069 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_24 2241 1778) (Block.part data24_25 0 2642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 2241 1778 (by decide +kernel)) (Block.ok.part holds24_25 0 2642 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_23 1871 2148) (Block.part data24_24 0 2241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 1871 2148 (by decide +kernel)) (Block.ok.part holds24_24 0 2241 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_22 1431 2587) (Block.part data24_23 0 1871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 1431 2587 (by decide +kernel)) (Block.ok.part holds24_23 0 1871 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_21 1148 2871) (Block.part data24_22 0 1431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 1148 2871 (by decide +kernel)) (Block.ok.part holds24_22 0 1431 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_20 847 3172) (Block.part data24_21 0 1148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 847 3172 (by decide +kernel)) (Block.ok.part holds24_21 0 1148 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_19 529 3490) (Block.part data24_20 0 847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 529 3490 (by decide +kernel)) (Block.ok.part holds24_20 0 847 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_18 150 3869) (Block.part data24_19 0 529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 150 3869 (by decide +kernel)) (Block.ok.part holds24_19 0 529 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_16 3827 192) (Block.add data24_17 (Block.part data24_18 0 150)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 3827 192 (by decide +kernel)) (Block.ok.add holds24_17 (Block.ok.part holds24_18 0 150 (by decide +kernel))))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_15 3635 384) (Block.part data24_16 0 3827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 3635 384 (by decide +kernel)) (Block.ok.part holds24_16 0 3827 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_14 3547 472) (Block.part data24_15 0 3635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 3547 472 (by decide +kernel)) (Block.ok.part holds24_15 0 3635 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_13 3428 591) (Block.part data24_14 0 3547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 3428 591 (by decide +kernel)) (Block.ok.part holds24_14 0 3547 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_12 3497 522) (Block.part data24_13 0 3428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 3497 522 (by decide +kernel)) (Block.ok.part holds24_13 0 3428 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_11 3797 221) (Block.part data24_12 0 3497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 3797 221 (by decide +kernel)) (Block.ok.part holds24_12 0 3497 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_10 4009 10) (Block.part data24_11 0 3797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 4009 10 (by decide +kernel)) (Block.ok.part holds24_11 0 3797 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.part data24_10 280 3729)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_10 280 3729 (by decide +kernel))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_9 520 3499) (Block.part data24_10 0 280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 520 3499 (by decide +kernel)) (Block.ok.part holds24_10 0 280 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_8 842 3177) (Block.part data24_9 0 520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 842 3177 (by decide +kernel)) (Block.ok.part holds24_9 0 520 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_7 1185 2834) (Block.part data24_8 0 842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 1185 2834 (by decide +kernel)) (Block.ok.part holds24_8 0 842 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_6 1375 2644) (Block.part data24_7 0 1185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1375 2644 (by decide +kernel)) (Block.ok.part holds24_7 0 1185 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 1501 2517) (Block.part data24_6 0 1375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1501 2517 (by decide +kernel)) (Block.ok.part holds24_6 0 1375 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 1919 2100) (Block.part data24_5 0 1501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1919 2100 (by decide +kernel)) (Block.ok.part holds24_5 0 1501 (by decide +kernel)))
