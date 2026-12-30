module

public import PeakReview.Proofs.Edge16S110S009.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,754 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_13 2080 1904) (Block.part data7_14 0 2513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2080 1904 (by decide +kernel)) (Block.ok.part holds7_14 0 2513 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_12 1760 2223) (Block.part data7_13 0 2080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1760 2223 (by decide +kernel)) (Block.ok.part holds7_13 0 2080 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_11 1553 2431) (Block.part data7_12 0 1760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1553 2431 (by decide +kernel)) (Block.ok.part holds7_12 0 1760 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_10 1270 2713) (Block.part data7_11 0 1553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 1270 2713 (by decide +kernel)) (Block.ok.part holds7_11 0 1553 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_9 1174 2810) (Block.part data7_10 0 1270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 1174 2810 (by decide +kernel)) (Block.ok.part holds7_10 0 1270 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 970 3013) (Block.part data7_9 0 1174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 970 3013 (by decide +kernel)) (Block.ok.part holds7_9 0 1174 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 905 3079) (Block.part data7_8 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 905 3079 (by decide +kernel)) (Block.ok.part holds7_8 0 970 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 804 3179) (Block.part data7_7 0 905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 804 3179 (by decide +kernel)) (Block.ok.part holds7_7 0 905 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 768 3216) (Block.part data7_6 0 804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 768 3216 (by decide +kernel)) (Block.ok.part holds7_6 0 804 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 589 3394) (Block.part data7_5 0 768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 589 3394 (by decide +kernel)) (Block.ok.part holds7_5 0 768 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 556 3428) (Block.part data7_4 0 589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 556 3428 (by decide +kernel)) (Block.ok.part holds7_4 0 589 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 407 3576) (Block.part data7_3 0 556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 407 3576 (by decide +kernel)) (Block.ok.part holds7_3 0 556 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 289 3695) (Block.part data7_2 0 407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 289 3695 (by decide +kernel)) (Block.ok.part holds7_2 0 407 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 289 (by decide +kernel)))

theorem holds5_29 : Block.ok 16 data5_29 :=
  Block.pass (b := (Block.add (Block.part data6_35 3023 914) data6_36)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_35 3023 914 (by decide +kernel)) holds6_36)

theorem holds5_28 : Block.ok 16 data5_28 :=
  Block.pass (b := (Block.add (Block.part data6_34 1967 1969) (Block.part data6_35 0 3023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_34 1967 1969 (by decide +kernel)) (Block.ok.part holds6_35 0 3023 (by decide +kernel)))

theorem holds5_27 : Block.ok 16 data5_27 :=
  Block.pass (b := (Block.add (Block.part data6_33 875 3062) (Block.part data6_34 0 1967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_33 875 3062 (by decide +kernel)) (Block.ok.part holds6_34 0 1967 (by decide +kernel)))

theorem holds5_26 : Block.ok 16 data5_26 :=
  Block.pass (b := (Block.add (Block.part data6_31 3756 180) (Block.add data6_32 (Block.part data6_33 0 875)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_31 3756 180 (by decide +kernel)) (Block.ok.add holds6_32 (Block.ok.part holds6_33 0 875 (by decide +kernel))))

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_30 2667 1270) (Block.part data6_31 0 3756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_30 2667 1270 (by decide +kernel)) (Block.ok.part holds6_31 0 3756 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_29 1863 2074) (Block.part data6_30 0 2667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_29 1863 2074 (by decide +kernel)) (Block.ok.part holds6_30 0 2667 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_28 1077 2859) (Block.part data6_29 0 1863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 1077 2859 (by decide +kernel)) (Block.ok.part holds6_29 0 1863 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_27 366 3571) (Block.part data6_28 0 1077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 366 3571 (by decide +kernel)) (Block.ok.part holds6_28 0 1077 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_25 3640 296) (Block.add data6_26 (Block.part data6_27 0 366)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 3640 296 (by decide +kernel)) (Block.ok.add holds6_26 (Block.ok.part holds6_27 0 366 (by decide +kernel))))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_24 2904 1033) (Block.part data6_25 0 3640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 2904 1033 (by decide +kernel)) (Block.ok.part holds6_25 0 3640 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_23 2155 1782) (Block.part data6_24 0 2904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 2155 1782 (by decide +kernel)) (Block.ok.part holds6_24 0 2904 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_22 1416 2520) (Block.part data6_23 0 2155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 1416 2520 (by decide +kernel)) (Block.ok.part holds6_23 0 2155 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_21 588 3349) (Block.part data6_22 0 1416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 588 3349 (by decide +kernel)) (Block.ok.part holds6_22 0 1416 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_19 3832 104) (Block.add data6_20 (Block.part data6_21 0 588)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 3832 104 (by decide +kernel)) (Block.ok.add holds6_20 (Block.ok.part holds6_21 0 588 (by decide +kernel))))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_18 2966 971) (Block.part data6_19 0 3832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2966 971 (by decide +kernel)) (Block.ok.part holds6_19 0 3832 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_17 2091 1845) (Block.part data6_18 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 2091 1845 (by decide +kernel)) (Block.ok.part holds6_18 0 2966 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_16 1139 2798) (Block.part data6_17 0 2091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1139 2798 (by decide +kernel)) (Block.ok.part holds6_17 0 2091 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_15 270 3667) (Block.part data6_16 0 1139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 270 3667 (by decide +kernel)) (Block.ok.part holds6_16 0 1139 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_13 3283 654) (Block.add data6_14 (Block.part data6_15 0 270)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3283 654 (by decide +kernel)) (Block.ok.add holds6_14 (Block.ok.part holds6_15 0 270 (by decide +kernel))))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_12 2286 1651) (Block.part data6_13 0 3283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2286 1651 (by decide +kernel)) (Block.ok.part holds6_13 0 3283 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_11 1403 2533) (Block.part data6_12 0 2286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1403 2533 (by decide +kernel)) (Block.ok.part holds6_12 0 2286 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_10 402 3535) (Block.part data6_11 0 1403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 402 3535 (by decide +kernel)) (Block.ok.part holds6_11 0 1403 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 3456 480) (Block.add data6_9 (Block.part data6_10 0 402)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 3456 480 (by decide +kernel)) (Block.ok.add holds6_9 (Block.ok.part holds6_10 0 402 (by decide +kernel))))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 2548 1389) (Block.part data6_8 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 2548 1389 (by decide +kernel)) (Block.ok.part holds6_8 0 3456 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_6 1609 2328) (Block.part data6_7 0 2548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 1609 2328 (by decide +kernel)) (Block.ok.part holds6_7 0 2548 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_5 649 3287) (Block.part data6_6 0 1609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 649 3287 (by decide +kernel)) (Block.ok.part holds6_6 0 1609 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 3550 387) (Block.add data6_4 (Block.part data6_5 0 649)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3550 387 (by decide +kernel)) (Block.ok.add holds6_4 (Block.ok.part holds6_5 0 649 (by decide +kernel))))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 2399 1537) (Block.part data6_3 0 3550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2399 1537 (by decide +kernel)) (Block.ok.part holds6_3 0 3550 (by decide +kernel)))
