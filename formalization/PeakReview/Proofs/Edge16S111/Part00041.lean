module

public import PeakReview.Proofs.Edge16S111.Part00034

/-! Terminal root 16. The kernel checks every transition on 166,699 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 2265 1762) (Block.part data23_5 0 1932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2265 1762 (by decide +kernel)) (Block.ok.part holds23_5 0 1932 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2827 1199) (Block.part data23_4 0 2265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2827 1199 (by decide +kernel)) (Block.ok.part holds23_4 0 2265 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 3372 655) (Block.part data23_3 0 2827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3372 655 (by decide +kernel)) (Block.ok.part holds23_3 0 2827 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3732 295) (Block.part data23_2 0 3372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3732 295 (by decide +kernel)) (Block.ok.part holds23_2 0 3372 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3929 97) (Block.part data23_1 0 3732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3929 97 (by decide +kernel)) (Block.ok.part holds23_1 0 3732 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3929)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3929 (by decide +kernel))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.part data22_38 2662 1339)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_38 2662 1339 (by decide +kernel))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.part data22_38 349 2313)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_38 349 2313 (by decide +kernel))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_37 1704 2297) (Block.part data22_38 0 349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 1704 2297 (by decide +kernel)) (Block.ok.part holds22_38 0 349 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_36 3158 842) (Block.part data22_37 0 1704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 3158 842 (by decide +kernel)) (Block.ok.part holds22_37 0 1704 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.part data22_36 496 2662)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_36 496 2662 (by decide +kernel))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_35 1789 2212) (Block.part data22_36 0 496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 1789 2212 (by decide +kernel)) (Block.ok.part holds22_36 0 496 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_34 3066 934) (Block.part data22_35 0 1789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3066 934 (by decide +kernel)) (Block.ok.part holds22_35 0 1789 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.part data22_34 195 2871)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_34 195 2871 (by decide +kernel))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_33 1333 2668) (Block.part data22_34 0 195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 1333 2668 (by decide +kernel)) (Block.ok.part holds22_34 0 195 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_32 2514 1486) (Block.part data22_33 0 1333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 2514 1486 (by decide +kernel)) (Block.ok.part holds22_33 0 1333 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_31 3599 402) (Block.part data22_32 0 2514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 3599 402 (by decide +kernel)) (Block.ok.part holds22_32 0 2514 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.part data22_31 451 3148)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_31 451 3148 (by decide +kernel))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_30 1600 2401) (Block.part data22_31 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 1600 2401 (by decide +kernel)) (Block.ok.part holds22_31 0 451 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_29 2935 1065) (Block.part data22_30 0 1600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 2935 1065 (by decide +kernel)) (Block.ok.part holds22_30 0 1600 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.part data22_29 244 2691)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_29 244 2691 (by decide +kernel))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_28 1396 2605) (Block.part data22_29 0 244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 1396 2605 (by decide +kernel)) (Block.ok.part holds22_29 0 244 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_27 2494 1506) (Block.part data22_28 0 1396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 2494 1506 (by decide +kernel)) (Block.ok.part holds22_28 0 1396 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_26 3465 536) (Block.part data22_27 0 2494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 3465 536 (by decide +kernel)) (Block.ok.part holds22_27 0 2494 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.part data22_26 181 3284)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_26 181 3284 (by decide +kernel))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_25 1057 2943) (Block.part data22_26 0 181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 1057 2943 (by decide +kernel)) (Block.ok.part holds22_26 0 181 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_24 1755 2246) (Block.part data22_25 0 1057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 1755 2246 (by decide +kernel)) (Block.ok.part holds22_25 0 1057 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_23 2366 1635) (Block.part data22_24 0 1755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 2366 1635 (by decide +kernel)) (Block.ok.part holds22_24 0 1755 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_22 2884 1116) (Block.part data22_23 0 2366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 2884 1116 (by decide +kernel)) (Block.ok.part holds22_23 0 2366 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_21 3406 595) (Block.part data22_22 0 2884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 3406 595 (by decide +kernel)) (Block.ok.part holds22_22 0 2884 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_20 3954 46) (Block.part data22_21 0 3406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3954 46 (by decide +kernel)) (Block.ok.part holds22_21 0 3406 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.part data22_20 592 3362)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_20 592 3362 (by decide +kernel))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_19 1110 2891) (Block.part data22_20 0 592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 1110 2891 (by decide +kernel)) (Block.ok.part holds22_20 0 592 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_18 1674 2326) (Block.part data22_19 0 1110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 1674 2326 (by decide +kernel)) (Block.ok.part holds22_19 0 1110 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_17 2115 1886) (Block.part data22_18 0 1674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2115 1886 (by decide +kernel)) (Block.ok.part holds22_18 0 1674 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_16 2629 1371) (Block.part data22_17 0 2115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2629 1371 (by decide +kernel)) (Block.ok.part holds22_17 0 2115 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_15 3253 748) (Block.part data22_16 0 2629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3253 748 (by decide +kernel)) (Block.ok.part holds22_16 0 2629 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.part data22_15 106 3147)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_15 106 3147 (by decide +kernel))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 680 3321) (Block.part data22_15 0 106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 680 3321 (by decide +kernel)) (Block.ok.part holds22_15 0 106 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_13 1152 2848) (Block.part data22_14 0 680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 1152 2848 (by decide +kernel)) (Block.ok.part holds22_14 0 680 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_12 1820 2181) (Block.part data22_13 0 1152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1820 2181 (by decide +kernel)) (Block.ok.part holds22_13 0 1152 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_11 2650 1350) (Block.part data22_12 0 1820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2650 1350 (by decide +kernel)) (Block.ok.part holds22_12 0 1820 (by decide +kernel)))
