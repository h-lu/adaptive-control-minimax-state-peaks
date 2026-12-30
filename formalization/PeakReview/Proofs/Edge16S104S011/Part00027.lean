module

public import PeakReview.Proofs.Edge16S104S011.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,080 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_31 : Block.ok 16 data6_31 :=
  Block.pass (b := (Block.add (Block.part data7_33 3384 602) data7_34)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_33 3384 602 (by decide +kernel)) holds7_34)

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_32 2756 1230) (Block.part data7_33 0 3384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_32 2756 1230 (by decide +kernel)) (Block.ok.part holds7_33 0 3384 (by decide +kernel)))

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_31 2196 1790) (Block.part data7_32 0 2756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 2196 1790 (by decide +kernel)) (Block.ok.part holds7_32 0 2756 (by decide +kernel)))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_30 1753 2233) (Block.part data7_31 0 2196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_30 1753 2233 (by decide +kernel)) (Block.ok.part holds7_31 0 2196 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_29 1237 2749) (Block.part data7_30 0 1753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_29 1237 2749 (by decide +kernel)) (Block.ok.part holds7_30 0 1753 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_28 783 3203) (Block.part data7_29 0 1237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 783 3203 (by decide +kernel)) (Block.ok.part holds7_29 0 1237 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_27 297 3689) (Block.part data7_28 0 783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 297 3689 (by decide +kernel)) (Block.ok.part holds7_28 0 783 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_25 3826 160) (Block.add data7_26 (Block.part data7_27 0 297)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 3826 160 (by decide +kernel)) (Block.ok.add holds7_26 (Block.ok.part holds7_27 0 297 (by decide +kernel))))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_24 3486 500) (Block.part data7_25 0 3826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 3486 500 (by decide +kernel)) (Block.ok.part holds7_25 0 3826 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_23 3138 848) (Block.part data7_24 0 3486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 3138 848 (by decide +kernel)) (Block.ok.part holds7_24 0 3486 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_22 2631 1355) (Block.part data7_23 0 3138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 2631 1355 (by decide +kernel)) (Block.ok.part holds7_23 0 3138 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_21 1970 2016) (Block.part data7_22 0 2631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 1970 2016 (by decide +kernel)) (Block.ok.part holds7_22 0 2631 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_20 1381 2605) (Block.part data7_21 0 1970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 1381 2605 (by decide +kernel)) (Block.ok.part holds7_21 0 1970 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_19 791 3195) (Block.part data7_20 0 1381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 791 3195 (by decide +kernel)) (Block.ok.part holds7_20 0 1381 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_18 179 3807) (Block.part data7_19 0 791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 179 3807 (by decide +kernel)) (Block.ok.part holds7_19 0 791 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_16 3645 341) (Block.add data7_17 (Block.part data7_18 0 179)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 3645 341 (by decide +kernel)) (Block.ok.add holds7_17 (Block.ok.part holds7_18 0 179 (by decide +kernel))))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_15 3064 922) (Block.part data7_16 0 3645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 3064 922 (by decide +kernel)) (Block.ok.part holds7_16 0 3645 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_14 2589 1397) (Block.part data7_15 0 3064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2589 1397 (by decide +kernel)) (Block.ok.part holds7_15 0 3064 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_13 2053 1933) (Block.part data7_14 0 2589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2053 1933 (by decide +kernel)) (Block.ok.part holds7_14 0 2589 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_12 1619 2367) (Block.part data7_13 0 2053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1619 2367 (by decide +kernel)) (Block.ok.part holds7_13 0 2053 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_11 1324 2662) (Block.part data7_12 0 1619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1324 2662 (by decide +kernel)) (Block.ok.part holds7_12 0 1619 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_10 990 2996) (Block.part data7_11 0 1324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 990 2996 (by decide +kernel)) (Block.ok.part holds7_11 0 1324 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_9 595 3391) (Block.part data7_10 0 990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 595 3391 (by decide +kernel)) (Block.ok.part holds7_10 0 990 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 384 3601) (Block.part data7_9 0 595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 384 3601 (by decide +kernel)) (Block.ok.part holds7_9 0 595 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 130 3856) (Block.part data7_8 0 384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 130 3856 (by decide +kernel)) (Block.ok.part holds7_8 0 384 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 3928 58) (Block.add data7_6 (Block.part data7_7 0 130)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3928 58 (by decide +kernel)) (Block.ok.add holds7_6 (Block.ok.part holds7_7 0 130 (by decide +kernel))))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 3803 183) (Block.part data7_5 0 3928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3803 183 (by decide +kernel)) (Block.ok.part holds7_5 0 3928 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 3887 99) (Block.part data7_4 0 3803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3887 99 (by decide +kernel)) (Block.ok.part holds7_4 0 3803 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_3 13 3874)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 13 3874 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 3978 8) (Block.add data7_2 (Block.part data7_3 0 13)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3978 8 (by decide +kernel)) (Block.ok.add holds7_2 (Block.ok.part holds7_3 0 13 (by decide +kernel))))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3956 29) (Block.part data7_1 0 3978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3956 29 (by decide +kernel)) (Block.ok.part holds7_1 0 3978 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3956)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3956 (by decide +kernel))

theorem holds5_26 : Block.ok 16 data5_26 :=
  Block.pass (b := (Block.add (Block.part data6_30 3168 839) data6_31)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_30 3168 839 (by decide +kernel)) holds6_31)

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_29 2459 1548) (Block.part data6_30 0 3168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_29 2459 1548 (by decide +kernel)) (Block.ok.part holds6_30 0 3168 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_28 1588 2418) (Block.part data6_29 0 2459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 1588 2418 (by decide +kernel)) (Block.ok.part holds6_29 0 2459 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_27 734 3273) (Block.part data6_28 0 1588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 734 3273 (by decide +kernel)) (Block.ok.part holds6_28 0 1588 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_25 3991 16) (Block.add data6_26 (Block.part data6_27 0 734)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 3991 16 (by decide +kernel)) (Block.ok.add holds6_26 (Block.ok.part holds6_27 0 734 (by decide +kernel))))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_24 3097 909) (Block.part data6_25 0 3991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 3097 909 (by decide +kernel)) (Block.ok.part holds6_25 0 3991 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_23 2312 1695) (Block.part data6_24 0 3097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 2312 1695 (by decide +kernel)) (Block.ok.part holds6_24 0 3097 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_22 1471 2536) (Block.part data6_23 0 2312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 1471 2536 (by decide +kernel)) (Block.ok.part holds6_23 0 2312 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_21 688 3319) (Block.part data6_22 0 1471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 688 3319 (by decide +kernel)) (Block.ok.part holds6_22 0 1471 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_19 3751 256) (Block.add data6_20 (Block.part data6_21 0 688)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 3751 256 (by decide +kernel)) (Block.ok.add holds6_20 (Block.ok.part holds6_21 0 688 (by decide +kernel))))
