module

public import PeakReview.Proofs.Press12.Part00114

/-! Terminal root 12. The kernel checks every transition on 146,631 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds36_42 : Block.ok 12 data36_42 :=
  Block.pass (b := (Block.add (Block.part data37_45 240 3856) (Block.part data37_46 0 579))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_45 240 3856 (by decide +kernel)) (Block.ok.part holds37_46 0 579 (by decide +kernel)))

theorem holds36_41 : Block.ok 12 data36_41 :=
  Block.pass (b := (Block.add (Block.part data37_43 3970 126) (Block.add data37_44 (Block.part data37_45 0 240)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_43 3970 126 (by decide +kernel)) (Block.ok.add holds37_44 (Block.ok.part holds37_45 0 240 (by decide +kernel))))

theorem holds36_40 : Block.ok 12 data36_40 :=
  Block.pass (b := (Block.add (Block.part data37_42 3736 360) (Block.part data37_43 0 3970))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_42 3736 360 (by decide +kernel)) (Block.ok.part holds37_43 0 3970 (by decide +kernel)))

theorem holds36_39 : Block.ok 12 data36_39 :=
  Block.pass (b := (Block.add (Block.part data37_41 3418 678) (Block.part data37_42 0 3736))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_41 3418 678 (by decide +kernel)) (Block.ok.part holds37_42 0 3736 (by decide +kernel)))

theorem holds36_38 : Block.ok 12 data36_38 :=
  Block.pass (b := (Block.add (Block.part data37_40 3162 934) (Block.part data37_41 0 3418))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_40 3162 934 (by decide +kernel)) (Block.ok.part holds37_41 0 3418 (by decide +kernel)))

theorem holds36_37 : Block.ok 12 data36_37 :=
  Block.pass (b := (Block.add (Block.part data37_39 2855 1241) (Block.part data37_40 0 3162))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_39 2855 1241 (by decide +kernel)) (Block.ok.part holds37_40 0 3162 (by decide +kernel)))

theorem holds36_36 : Block.ok 12 data36_36 :=
  Block.pass (b := (Block.add (Block.part data37_38 2718 1378) (Block.part data37_39 0 2855))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_38 2718 1378 (by decide +kernel)) (Block.ok.part holds37_39 0 2855 (by decide +kernel)))

theorem holds36_35 : Block.ok 12 data36_35 :=
  Block.pass (b := (Block.add (Block.part data37_37 2487 1609) (Block.part data37_38 0 2718))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_37 2487 1609 (by decide +kernel)) (Block.ok.part holds37_38 0 2718 (by decide +kernel)))

theorem holds36_34 : Block.ok 12 data36_34 :=
  Block.pass (b := (Block.add (Block.part data37_36 2178 1918) (Block.part data37_37 0 2487))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_36 2178 1918 (by decide +kernel)) (Block.ok.part holds37_37 0 2487 (by decide +kernel)))

theorem holds36_33 : Block.ok 12 data36_33 :=
  Block.pass (b := (Block.add (Block.part data37_35 1983 2113) (Block.part data37_36 0 2178))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_35 1983 2113 (by decide +kernel)) (Block.ok.part holds37_36 0 2178 (by decide +kernel)))

theorem holds36_32 : Block.ok 12 data36_32 :=
  Block.pass (b := (Block.add (Block.part data37_34 1743 2353) (Block.part data37_35 0 1983))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_34 1743 2353 (by decide +kernel)) (Block.ok.part holds37_35 0 1983 (by decide +kernel)))

theorem holds36_31 : Block.ok 12 data36_31 :=
  Block.pass (b := (Block.add (Block.part data37_33 1400 2696) (Block.part data37_34 0 1743))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_33 1400 2696 (by decide +kernel)) (Block.ok.part holds37_34 0 1743 (by decide +kernel)))

theorem holds36_30 : Block.ok 12 data36_30 :=
  Block.pass (b := (Block.add (Block.part data37_32 1061 3034) (Block.part data37_33 0 1400))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_32 1061 3034 (by decide +kernel)) (Block.ok.part holds37_33 0 1400 (by decide +kernel)))

theorem holds36_29 : Block.ok 12 data36_29 :=
  Block.pass (b := (Block.add (Block.part data37_31 869 3227) (Block.part data37_32 0 1061))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_31 869 3227 (by decide +kernel)) (Block.ok.part holds37_32 0 1061 (by decide +kernel)))

theorem holds36_28 : Block.ok 12 data36_28 :=
  Block.pass (b := (Block.add (Block.part data37_30 604 3492) (Block.part data37_31 0 869))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_30 604 3492 (by decide +kernel)) (Block.ok.part holds37_31 0 869 (by decide +kernel)))

theorem holds36_27 : Block.ok 12 data36_27 :=
  Block.pass (b := (Block.add (Block.part data37_29 135 3961) (Block.part data37_30 0 604))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_29 135 3961 (by decide +kernel)) (Block.ok.part holds37_30 0 604 (by decide +kernel)))

theorem holds36_26 : Block.ok 12 data36_26 :=
  Block.pass (b := (Block.add (Block.part data37_27 3727 369) (Block.add data37_28 (Block.part data37_29 0 135)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_27 3727 369 (by decide +kernel)) (Block.ok.add holds37_28 (Block.ok.part holds37_29 0 135 (by decide +kernel))))

theorem holds36_25 : Block.ok 12 data36_25 :=
  Block.pass (b := (Block.add (Block.part data37_26 3429 667) (Block.part data37_27 0 3727))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_26 3429 667 (by decide +kernel)) (Block.ok.part holds37_27 0 3727 (by decide +kernel)))

theorem holds36_24 : Block.ok 12 data36_24 :=
  Block.pass (b := (Block.add (Block.part data37_25 3374 722) (Block.part data37_26 0 3429))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_25 3374 722 (by decide +kernel)) (Block.ok.part holds37_26 0 3429 (by decide +kernel)))

theorem holds36_23 : Block.ok 12 data36_23 :=
  Block.pass (b := (Block.add (Block.part data37_24 3319 777) (Block.part data37_25 0 3374))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_24 3319 777 (by decide +kernel)) (Block.ok.part holds37_25 0 3374 (by decide +kernel)))

theorem holds36_22 : Block.ok 12 data36_22 :=
  Block.pass (b := (Block.add (Block.part data37_23 3093 1003) (Block.part data37_24 0 3319))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_23 3093 1003 (by decide +kernel)) (Block.ok.part holds37_24 0 3319 (by decide +kernel)))

theorem holds36_21 : Block.ok 12 data36_21 :=
  Block.pass (b := (Block.add (Block.part data37_22 2943 1153) (Block.part data37_23 0 3093))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_22 2943 1153 (by decide +kernel)) (Block.ok.part holds37_23 0 3093 (by decide +kernel)))

theorem holds36_20 : Block.ok 12 data36_20 :=
  Block.pass (b := (Block.add (Block.part data37_21 2918 1178) (Block.part data37_22 0 2943))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_21 2918 1178 (by decide +kernel)) (Block.ok.part holds37_22 0 2943 (by decide +kernel)))

theorem holds36_19 : Block.ok 12 data36_19 :=
  Block.pass (b := (Block.add (Block.part data37_20 2787 1309) (Block.part data37_21 0 2918))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_20 2787 1309 (by decide +kernel)) (Block.ok.part holds37_21 0 2918 (by decide +kernel)))

theorem holds36_18 : Block.ok 12 data36_18 :=
  Block.pass (b := (Block.add (Block.part data37_19 2557 1539) (Block.part data37_20 0 2787))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_19 2557 1539 (by decide +kernel)) (Block.ok.part holds37_20 0 2787 (by decide +kernel)))

theorem holds36_17 : Block.ok 12 data36_17 :=
  Block.pass (b := (Block.add (Block.part data37_18 2489 1607) (Block.part data37_19 0 2557))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_18 2489 1607 (by decide +kernel)) (Block.ok.part holds37_19 0 2557 (by decide +kernel)))

theorem holds36_16 : Block.ok 12 data36_16 :=
  Block.pass (b := (Block.add (Block.part data37_17 2212 1884) (Block.part data37_18 0 2489))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_17 2212 1884 (by decide +kernel)) (Block.ok.part holds37_18 0 2489 (by decide +kernel)))

theorem holds36_15 : Block.ok 12 data36_15 :=
  Block.pass (b := (Block.add (Block.part data37_16 2042 2053) (Block.part data37_17 0 2212))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_16 2042 2053 (by decide +kernel)) (Block.ok.part holds37_17 0 2212 (by decide +kernel)))

theorem holds36_14 : Block.ok 12 data36_14 :=
  Block.pass (b := (Block.add (Block.part data37_15 1867 2229) (Block.part data37_16 0 2042))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_15 1867 2229 (by decide +kernel)) (Block.ok.part holds37_16 0 2042 (by decide +kernel)))

theorem holds36_13 : Block.ok 12 data36_13 :=
  Block.pass (b := (Block.add (Block.part data37_14 1599 2497) (Block.part data37_15 0 1867))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_14 1599 2497 (by decide +kernel)) (Block.ok.part holds37_15 0 1867 (by decide +kernel)))

theorem holds36_12 : Block.ok 12 data36_12 :=
  Block.pass (b := (Block.add (Block.part data37_13 1342 2754) (Block.part data37_14 0 1599))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_13 1342 2754 (by decide +kernel)) (Block.ok.part holds37_14 0 1599 (by decide +kernel)))

theorem holds36_11 : Block.ok 12 data36_11 :=
  Block.pass (b := (Block.add (Block.part data37_12 1067 3029) (Block.part data37_13 0 1342))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_12 1067 3029 (by decide +kernel)) (Block.ok.part holds37_13 0 1342 (by decide +kernel)))

theorem holds36_10 : Block.ok 12 data36_10 :=
  Block.pass (b := (Block.add (Block.part data37_11 531 3565) (Block.part data37_12 0 1067))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_11 531 3565 (by decide +kernel)) (Block.ok.part holds37_12 0 1067 (by decide +kernel)))

theorem holds36_9 : Block.ok 12 data36_9 :=
  Block.pass (b := (Block.add (Block.part data37_10 124 3972) (Block.part data37_11 0 531))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_10 124 3972 (by decide +kernel)) (Block.ok.part holds37_11 0 531 (by decide +kernel)))

theorem holds36_8 : Block.ok 12 data36_8 :=
  Block.pass (b := (Block.add (Block.part data37_8 3746 350) (Block.add data37_9 (Block.part data37_10 0 124)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_8 3746 350 (by decide +kernel)) (Block.ok.add holds37_9 (Block.ok.part holds37_10 0 124 (by decide +kernel))))

theorem holds36_7 : Block.ok 12 data36_7 :=
  Block.pass (b := (Block.add (Block.part data37_7 3402 694) (Block.part data37_8 0 3746))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_7 3402 694 (by decide +kernel)) (Block.ok.part holds37_8 0 3746 (by decide +kernel)))
