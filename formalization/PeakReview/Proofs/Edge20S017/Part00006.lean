module

public import PeakReview.Proofs.Edge20S017S000.Part00006
public import PeakReview.Proofs.Edge20S017S001.Part00010
public import PeakReview.Proofs.Edge20S017S002.Part00006
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S017.Data

/-! Terminal root 20. The kernel checks every transition on 168,116 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds22_35 : Block.ok 20 data22_35 :=
  Block.pass (b := (Block.part Edge20S017S002.data0_11 1272 2665)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S017S002.holds0_11 1272 2665 (by decide +kernel))

theorem holds22_34 : Block.ok 20 data22_34 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S002.data0_10 2418 1519) (Block.part Edge20S017S002.data0_11 0 1272))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S002.holds0_10 2418 1519 (by decide +kernel)) (Block.ok.part Edge20S017S002.holds0_11 0 1272 (by decide +kernel)))

theorem holds22_33 : Block.ok 20 data22_33 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S002.data0_9 3885 52) (Block.part Edge20S017S002.data0_10 0 2418))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S002.holds0_9 3885 52 (by decide +kernel)) (Block.ok.part Edge20S017S002.holds0_10 0 2418 (by decide +kernel)))

theorem holds22_32 : Block.ok 20 data22_32 :=
  Block.pass (b := (Block.part Edge20S017S002.data0_9 1065 2820)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S017S002.holds0_9 1065 2820 (by decide +kernel))

theorem holds22_31 : Block.ok 20 data22_31 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S002.data0_8 1279 2657) (Block.part Edge20S017S002.data0_9 0 1065))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S002.holds0_8 1279 2657 (by decide +kernel)) (Block.ok.part Edge20S017S002.holds0_9 0 1065 (by decide +kernel)))

theorem holds22_30 : Block.ok 20 data22_30 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S002.data0_7 1676 2261) (Block.part Edge20S017S002.data0_8 0 1279))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S002.holds0_7 1676 2261 (by decide +kernel)) (Block.ok.part Edge20S017S002.holds0_8 0 1279 (by decide +kernel)))

theorem holds22_29 : Block.ok 20 data22_29 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S002.data0_6 2294 1643) (Block.part Edge20S017S002.data0_7 0 1676))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S002.holds0_6 2294 1643 (by decide +kernel)) (Block.ok.part Edge20S017S002.holds0_7 0 1676 (by decide +kernel)))

theorem holds22_28 : Block.ok 20 data22_28 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S002.data0_5 2334 1603) (Block.part Edge20S017S002.data0_6 0 2294))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S002.holds0_5 2334 1603 (by decide +kernel)) (Block.ok.part Edge20S017S002.holds0_6 0 2294 (by decide +kernel)))

theorem holds22_27 : Block.ok 20 data22_27 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S002.data0_4 2131 1805) (Block.part Edge20S017S002.data0_5 0 2334))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S002.holds0_4 2131 1805 (by decide +kernel)) (Block.ok.part Edge20S017S002.holds0_5 0 2334 (by decide +kernel)))

theorem holds22_26 : Block.ok 20 data22_26 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S002.data0_3 1824 2113) (Block.part Edge20S017S002.data0_4 0 2131))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S002.holds0_3 1824 2113 (by decide +kernel)) (Block.ok.part Edge20S017S002.holds0_4 0 2131 (by decide +kernel)))

theorem holds22_25 : Block.ok 20 data22_25 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S002.data0_2 1483 2454) (Block.part Edge20S017S002.data0_3 0 1824))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S002.holds0_2 1483 2454 (by decide +kernel)) (Block.ok.part Edge20S017S002.holds0_3 0 1824 (by decide +kernel)))

theorem holds22_24 : Block.ok 20 data22_24 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S002.data0_1 1141 2796) (Block.part Edge20S017S002.data0_2 0 1483))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S002.holds0_1 1141 2796 (by decide +kernel)) (Block.ok.part Edge20S017S002.holds0_2 0 1483 (by decide +kernel)))

theorem holds22_23 : Block.ok 20 data22_23 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S002.data0_0 695 3241) (Block.part Edge20S017S002.data0_1 0 1141))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S002.holds0_0 695 3241 (by decide +kernel)) (Block.ok.part Edge20S017S002.holds0_1 0 1141 (by decide +kernel)))

theorem holds22_22 : Block.ok 20 data22_22 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S001.data0_11 238 3699) (Block.part Edge20S017S002.data0_0 0 695))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S001.holds0_11 238 3699 (by decide +kernel)) (Block.ok.part Edge20S017S002.holds0_0 0 695 (by decide +kernel)))

theorem holds22_21 : Block.ok 20 data22_21 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S001.data0_9 3684 253) (Block.add Edge20S017S001.data0_10 (Block.part Edge20S017S001.data0_11 0 238)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S001.holds0_9 3684 253 (by decide +kernel)) (Block.ok.add Edge20S017S001.holds0_10 (Block.ok.part Edge20S017S001.holds0_11 0 238 (by decide +kernel))))

theorem holds22_20 : Block.ok 20 data22_20 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S001.data0_8 3400 536) (Block.part Edge20S017S001.data0_9 0 3684))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S001.holds0_8 3400 536 (by decide +kernel)) (Block.ok.part Edge20S017S001.holds0_9 0 3684 (by decide +kernel)))

theorem holds22_19 : Block.ok 20 data22_19 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S001.data0_7 3201 736) (Block.part Edge20S017S001.data0_8 0 3400))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S001.holds0_7 3201 736 (by decide +kernel)) (Block.ok.part Edge20S017S001.holds0_8 0 3400 (by decide +kernel)))

theorem holds22_18 : Block.ok 20 data22_18 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S001.data0_6 3044 893) (Block.part Edge20S017S001.data0_7 0 3201))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S001.holds0_6 3044 893 (by decide +kernel)) (Block.ok.part Edge20S017S001.holds0_7 0 3201 (by decide +kernel)))

theorem holds22_17 : Block.ok 20 data22_17 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S001.data0_5 2605 1332) (Block.part Edge20S017S001.data0_6 0 3044))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S001.holds0_5 2605 1332 (by decide +kernel)) (Block.ok.part Edge20S017S001.holds0_6 0 3044 (by decide +kernel)))

theorem holds22_16 : Block.ok 20 data22_16 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S001.data0_4 2043 1893) (Block.part Edge20S017S001.data0_5 0 2605))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S001.holds0_4 2043 1893 (by decide +kernel)) (Block.ok.part Edge20S017S001.holds0_5 0 2605 (by decide +kernel)))

theorem holds22_15 : Block.ok 20 data22_15 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S001.data0_3 1483 2454) (Block.part Edge20S017S001.data0_4 0 2043))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S001.holds0_3 1483 2454 (by decide +kernel)) (Block.ok.part Edge20S017S001.holds0_4 0 2043 (by decide +kernel)))

theorem holds22_14 : Block.ok 20 data22_14 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S001.data0_2 944 2993) (Block.part Edge20S017S001.data0_3 0 1483))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S001.holds0_2 944 2993 (by decide +kernel)) (Block.ok.part Edge20S017S001.holds0_3 0 1483 (by decide +kernel)))

theorem holds22_13 : Block.ok 20 data22_13 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S001.data0_1 494 3443) (Block.part Edge20S017S001.data0_2 0 944))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S001.holds0_1 494 3443 (by decide +kernel)) (Block.ok.part Edge20S017S001.holds0_2 0 944 (by decide +kernel)))

theorem holds22_12 : Block.ok 20 data22_12 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S001.data0_0 111 3825) (Block.part Edge20S017S001.data0_1 0 494))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S001.holds0_0 111 3825 (by decide +kernel)) (Block.ok.part Edge20S017S001.holds0_1 0 494 (by decide +kernel)))

theorem holds22_11 : Block.ok 20 data22_11 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S000.data0_10 3673 264) (Block.add Edge20S017S000.data0_11 (Block.part Edge20S017S001.data0_0 0 111)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S000.holds0_10 3673 264 (by decide +kernel)) (Block.ok.add Edge20S017S000.holds0_11 (Block.ok.part Edge20S017S001.holds0_0 0 111 (by decide +kernel))))

theorem holds22_10 : Block.ok 20 data22_10 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S000.data0_9 3242 694) (Block.part Edge20S017S000.data0_10 0 3673))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S000.holds0_9 3242 694 (by decide +kernel)) (Block.ok.part Edge20S017S000.holds0_10 0 3673 (by decide +kernel)))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S000.data0_8 2981 956) (Block.part Edge20S017S000.data0_9 0 3242))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S000.holds0_8 2981 956 (by decide +kernel)) (Block.ok.part Edge20S017S000.holds0_9 0 3242 (by decide +kernel)))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S000.data0_7 2825 1112) (Block.part Edge20S017S000.data0_8 0 2981))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S000.holds0_7 2825 1112 (by decide +kernel)) (Block.ok.part Edge20S017S000.holds0_8 0 2981 (by decide +kernel)))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S000.data0_6 2812 1124) (Block.part Edge20S017S000.data0_7 0 2825))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S000.holds0_6 2812 1124 (by decide +kernel)) (Block.ok.part Edge20S017S000.holds0_7 0 2825 (by decide +kernel)))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S000.data0_5 3094 843) (Block.part Edge20S017S000.data0_6 0 2812))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S000.holds0_5 3094 843 (by decide +kernel)) (Block.ok.part Edge20S017S000.holds0_6 0 2812 (by decide +kernel)))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S000.data0_4 3173 764) (Block.part Edge20S017S000.data0_5 0 3094))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S000.holds0_4 3173 764 (by decide +kernel)) (Block.ok.part Edge20S017S000.holds0_5 0 3094 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S000.data0_3 3096 840) (Block.part Edge20S017S000.data0_4 0 3173))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S000.holds0_3 3096 840 (by decide +kernel)) (Block.ok.part Edge20S017S000.holds0_4 0 3173 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S000.data0_2 2966 971) (Block.part Edge20S017S000.data0_3 0 3096))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S000.holds0_2 2966 971 (by decide +kernel)) (Block.ok.part Edge20S017S000.holds0_3 0 3096 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S000.data0_1 3084 853) (Block.part Edge20S017S000.data0_2 0 2966))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S000.holds0_1 3084 853 (by decide +kernel)) (Block.ok.part Edge20S017S000.holds0_2 0 2966 (by decide +kernel)))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part Edge20S017S000.data0_0 3397 539) (Block.part Edge20S017S000.data0_1 0 3084))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S017S000.holds0_0 3397 539 (by decide +kernel)) (Block.ok.part Edge20S017S000.holds0_1 0 3084 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part Edge20S017S000.data0_0 0 3397)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S017S000.holds0_0 0 3397 (by decide +kernel))

theorem holds21_39 : Block.ok 20 data21_39 :=
  Block.pass (b := (Block.part data22_35 1347 2666)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_35 1347 2666 (by decide +kernel))

theorem holds21_38 : Block.ok 20 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_34 2502 1510) (Block.part data22_35 0 1347))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 2502 1510 (by decide +kernel)) (Block.ok.part holds22_35 0 1347 (by decide +kernel)))

theorem holds21_37 : Block.ok 20 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_33 3872 140) (Block.part data22_34 0 2502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 3872 140 (by decide +kernel)) (Block.ok.part holds22_34 0 2502 (by decide +kernel)))

theorem holds21_36 : Block.ok 20 data21_36 :=
  Block.pass (b := (Block.part data22_33 1766 2106)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_33 1766 2106 (by decide +kernel))

theorem holds21_35 : Block.ok 20 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_32 3582 430) (Block.part data22_33 0 1766))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 3582 430 (by decide +kernel)) (Block.ok.part holds22_33 0 1766 (by decide +kernel)))

theorem holds21_34 : Block.ok 20 data21_34 :=
  Block.pass (b := (Block.part data22_32 986 2596)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_32 986 2596 (by decide +kernel))
