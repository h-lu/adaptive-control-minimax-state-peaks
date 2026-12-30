module

public import PeakReview.Proofs.Edge16S102.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,408 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_27 3747 267) (Block.add data23_28 (Block.part data23_29 0 456)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 3747 267 (by decide +kernel)) (Block.ok.add holds23_28 (Block.ok.part holds23_29 0 456 (by decide +kernel))))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_26 3074 939) (Block.part data23_27 0 3747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 3074 939 (by decide +kernel)) (Block.ok.part holds23_27 0 3747 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_25 2411 1603) (Block.part data23_26 0 3074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 2411 1603 (by decide +kernel)) (Block.ok.part holds23_26 0 3074 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_24 1714 2300) (Block.part data23_25 0 2411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 1714 2300 (by decide +kernel)) (Block.ok.part holds23_25 0 2411 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_23 1150 2863) (Block.part data23_24 0 1714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 1150 2863 (by decide +kernel)) (Block.ok.part holds23_24 0 1714 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_22 664 3350) (Block.part data23_23 0 1150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 664 3350 (by decide +kernel)) (Block.ok.part holds23_23 0 1150 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_21 290 3724) (Block.part data23_22 0 664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 290 3724 (by decide +kernel)) (Block.ok.part holds23_22 0 664 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_20 41 3972) (Block.part data23_21 0 290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 41 3972 (by decide +kernel)) (Block.ok.part holds23_21 0 290 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_18 3953 60) (Block.add data23_19 (Block.part data23_20 0 41)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 3953 60 (by decide +kernel)) (Block.ok.add holds23_19 (Block.ok.part holds23_20 0 41 (by decide +kernel))))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.part data23_18 23 3930)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_18 23 3930 (by decide +kernel))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_17 189 3825) (Block.part data23_18 0 23))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 189 3825 (by decide +kernel)) (Block.ok.part holds23_18 0 23 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_16 498 3516) (Block.part data23_17 0 189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 498 3516 (by decide +kernel)) (Block.ok.part holds23_17 0 189 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_15 1011 3002) (Block.part data23_16 0 498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 1011 3002 (by decide +kernel)) (Block.ok.part holds23_16 0 498 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_14 1534 2480) (Block.part data23_15 0 1011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 1534 2480 (by decide +kernel)) (Block.ok.part holds23_15 0 1011 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_13 2081 1932) (Block.part data23_14 0 1534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 2081 1932 (by decide +kernel)) (Block.ok.part holds23_14 0 1534 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_12 2592 1422) (Block.part data23_13 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2592 1422 (by decide +kernel)) (Block.ok.part holds23_13 0 2081 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_11 3180 834) (Block.part data23_12 0 2592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 3180 834 (by decide +kernel)) (Block.ok.part holds23_12 0 2592 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_10 3874 139) (Block.part data23_11 0 3180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 3874 139 (by decide +kernel)) (Block.ok.part holds23_11 0 3180 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.part data23_10 508 3366)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_10 508 3366 (by decide +kernel))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_9 1057 2957) (Block.part data23_10 0 508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1057 2957 (by decide +kernel)) (Block.ok.part holds23_10 0 508 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_8 1608 2406) (Block.part data23_9 0 1057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1608 2406 (by decide +kernel)) (Block.ok.part holds23_9 0 1057 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_7 2134 1879) (Block.part data23_8 0 1608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2134 1879 (by decide +kernel)) (Block.ok.part holds23_8 0 1608 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 2836 1178) (Block.part data23_7 0 2134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2836 1178 (by decide +kernel)) (Block.ok.part holds23_7 0 2134 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 3532 481) (Block.part data23_6 0 2836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 3532 481 (by decide +kernel)) (Block.ok.part holds23_6 0 2836 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.part data23_5 126 3406)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_5 126 3406 (by decide +kernel))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 743 3271) (Block.part data23_5 0 126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 743 3271 (by decide +kernel)) (Block.ok.part holds23_5 0 126 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 1488 2526) (Block.part data23_4 0 743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1488 2526 (by decide +kernel)) (Block.ok.part holds23_4 0 743 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2227 1786) (Block.part data23_3 0 1488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2227 1786 (by decide +kernel)) (Block.ok.part holds23_3 0 1488 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2931 1083) (Block.part data23_2 0 2227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2931 1083 (by decide +kernel)) (Block.ok.part holds23_2 0 2227 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3508 505) (Block.part data23_1 0 2931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3508 505 (by decide +kernel)) (Block.ok.part holds23_1 0 2931 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3508)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3508 (by decide +kernel))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_47 3609 417) data22_48)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 3609 417 (by decide +kernel)) holds22_48)

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_46 3038 988) (Block.part data22_47 0 3609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 3038 988 (by decide +kernel)) (Block.ok.part holds22_47 0 3609 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_45 2425 1600) (Block.part data22_46 0 3038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 2425 1600 (by decide +kernel)) (Block.ok.part holds22_46 0 3038 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_44 1747 2279) (Block.part data22_45 0 2425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 1747 2279 (by decide +kernel)) (Block.ok.part holds22_45 0 2425 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_43 980 3046) (Block.part data22_44 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 980 3046 (by decide +kernel)) (Block.ok.part holds22_44 0 1747 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_42 285 3741) (Block.part data22_43 0 980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 285 3741 (by decide +kernel)) (Block.ok.part holds22_43 0 980 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_40 3705 321) (Block.add data22_41 (Block.part data22_42 0 285)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 3705 321 (by decide +kernel)) (Block.ok.add holds22_41 (Block.ok.part holds22_42 0 285 (by decide +kernel))))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_39 2990 1036) (Block.part data22_40 0 3705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 2990 1036 (by decide +kernel)) (Block.ok.part holds22_40 0 3705 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_38 2312 1714) (Block.part data22_39 0 2990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 2312 1714 (by decide +kernel)) (Block.ok.part holds22_39 0 2990 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_37 1637 2388) (Block.part data22_38 0 2312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 1637 2388 (by decide +kernel)) (Block.ok.part holds22_38 0 2312 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_36 1073 2953) (Block.part data22_37 0 1637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 1073 2953 (by decide +kernel)) (Block.ok.part holds22_37 0 1637 (by decide +kernel)))
