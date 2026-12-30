module

public import PeakReview.Proofs.Edge16S031.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,651 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_18 424 3570) (Block.part data23_19 0 562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 424 3570 (by decide +kernel)) (Block.ok.part holds23_19 0 562 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_17 383 3612) (Block.part data23_18 0 424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 383 3612 (by decide +kernel)) (Block.ok.part holds23_18 0 424 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_16 450 3544) (Block.part data23_17 0 383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 450 3544 (by decide +kernel)) (Block.ok.part holds23_17 0 383 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_15 708 3286) (Block.part data23_16 0 450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 708 3286 (by decide +kernel)) (Block.ok.part holds23_16 0 450 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_14 1143 2852) (Block.part data23_15 0 708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 1143 2852 (by decide +kernel)) (Block.ok.part holds23_15 0 708 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_13 1356 2638) (Block.part data23_14 0 1143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 1356 2638 (by decide +kernel)) (Block.ok.part holds23_14 0 1143 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_12 1288 2707) (Block.part data23_13 0 1356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 1288 2707 (by decide +kernel)) (Block.ok.part holds23_13 0 1356 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_11 1139 2855) (Block.part data23_12 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1139 2855 (by decide +kernel)) (Block.ok.part holds23_12 0 1288 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_10 1039 2955) (Block.part data23_11 0 1139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 1039 2955 (by decide +kernel)) (Block.ok.part holds23_11 0 1139 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 1138 2857) (Block.part data23_10 0 1039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1138 2857 (by decide +kernel)) (Block.ok.part holds23_10 0 1039 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 1169 2825) (Block.part data23_9 0 1138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1169 2825 (by decide +kernel)) (Block.ok.part holds23_9 0 1138 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 1195 2800) (Block.part data23_8 0 1169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1195 2800 (by decide +kernel)) (Block.ok.part holds23_8 0 1169 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 1140 2854) (Block.part data23_7 0 1195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1140 2854 (by decide +kernel)) (Block.ok.part holds23_7 0 1195 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 1197 2797) (Block.part data23_6 0 1140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1197 2797 (by decide +kernel)) (Block.ok.part holds23_6 0 1140 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 1479 2516) (Block.part data23_5 0 1197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1479 2516 (by decide +kernel)) (Block.ok.part holds23_5 0 1197 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 1889 2105) (Block.part data23_4 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1889 2105 (by decide +kernel)) (Block.ok.part holds23_4 0 1479 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2085 1910) (Block.part data23_3 0 1889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2085 1910 (by decide +kernel)) (Block.ok.part holds23_3 0 1889 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2561 1433) (Block.part data23_2 0 2085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2561 1433 (by decide +kernel)) (Block.ok.part holds23_2 0 2085 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3233 761) (Block.part data23_1 0 2561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3233 761 (by decide +kernel)) (Block.ok.part holds23_1 0 2561 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3233)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3233 (by decide +kernel))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.part data22_43 205 3798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_43 205 3798 (by decide +kernel))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_42 533 3469) (Block.part data22_43 0 205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 533 3469 (by decide +kernel)) (Block.ok.part holds22_43 0 205 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_41 940 3063) (Block.part data22_42 0 533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 940 3063 (by decide +kernel)) (Block.ok.part holds22_42 0 533 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_40 1279 2723) (Block.part data22_41 0 940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 1279 2723 (by decide +kernel)) (Block.ok.part holds22_41 0 940 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_39 1659 2343) (Block.part data22_40 0 1279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 1659 2343 (by decide +kernel)) (Block.ok.part holds22_40 0 1279 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_38 2140 1863) (Block.part data22_39 0 1659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 2140 1863 (by decide +kernel)) (Block.ok.part holds22_39 0 1659 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_37 2625 1377) (Block.part data22_38 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 2625 1377 (by decide +kernel)) (Block.ok.part holds22_38 0 2140 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_36 3190 813) (Block.part data22_37 0 2625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 3190 813 (by decide +kernel)) (Block.ok.part holds22_37 0 2625 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_35 3473 529) (Block.part data22_36 0 3190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 3473 529 (by decide +kernel)) (Block.ok.part holds22_36 0 3190 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_34 3743 259) (Block.part data22_35 0 3473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3743 259 (by decide +kernel)) (Block.ok.part holds22_35 0 3473 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.part data22_34 23 3720)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_34 23 3720 (by decide +kernel))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_33 99 3904) (Block.part data22_34 0 23))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 99 3904 (by decide +kernel)) (Block.ok.part holds22_34 0 23 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_32 355 3647) (Block.part data22_33 0 99))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 355 3647 (by decide +kernel)) (Block.ok.part holds22_33 0 99 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_31 658 3345) (Block.part data22_32 0 355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 658 3345 (by decide +kernel)) (Block.ok.part holds22_32 0 355 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_30 979 3023) (Block.part data22_31 0 658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 979 3023 (by decide +kernel)) (Block.ok.part holds22_31 0 658 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_29 1522 2480) (Block.part data22_30 0 979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 1522 2480 (by decide +kernel)) (Block.ok.part holds22_30 0 979 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_28 2091 1912) (Block.part data22_29 0 1522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 2091 1912 (by decide +kernel)) (Block.ok.part holds22_29 0 1522 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_27 2511 1491) (Block.part data22_28 0 2091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 2511 1491 (by decide +kernel)) (Block.ok.part holds22_28 0 2091 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_26 2886 1116) (Block.part data22_27 0 2511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 2886 1116 (by decide +kernel)) (Block.ok.part holds22_27 0 2511 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_25 3330 673) (Block.part data22_26 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 3330 673 (by decide +kernel)) (Block.ok.part holds22_26 0 2886 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_24 3801 201) (Block.part data22_25 0 3330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 3801 201 (by decide +kernel)) (Block.ok.part holds22_25 0 3330 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.part data22_24 341 3460)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_24 341 3460 (by decide +kernel))
