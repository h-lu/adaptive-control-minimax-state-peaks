module

public import PeakReview.Proofs.Edge16S110S010.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,869 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_20 952 3006) (Block.part data8_21 0 699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 952 3006 (by decide +kernel)) (Block.ok.part holds8_21 0 699 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_19 1350 2608) (Block.part data8_20 0 952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 1350 2608 (by decide +kernel)) (Block.ok.part holds8_20 0 952 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_18 1445 2513) (Block.part data8_19 0 1350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 1445 2513 (by decide +kernel)) (Block.ok.part holds8_19 0 1350 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_17 1726 2232) (Block.part data8_18 0 1445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 1726 2232 (by decide +kernel)) (Block.ok.part holds8_18 0 1445 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_16 2045 1913) (Block.part data8_17 0 1726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 2045 1913 (by decide +kernel)) (Block.ok.part holds8_17 0 1726 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_15 2401 1557) (Block.part data8_16 0 2045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2401 1557 (by decide +kernel)) (Block.ok.part holds8_16 0 2045 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_14 2741 1217) (Block.part data8_15 0 2401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2741 1217 (by decide +kernel)) (Block.ok.part holds8_15 0 2401 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_13 3064 894) (Block.part data8_14 0 2741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 3064 894 (by decide +kernel)) (Block.ok.part holds8_14 0 2741 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_12 3412 547) (Block.part data8_13 0 3064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3412 547 (by decide +kernel)) (Block.ok.part holds8_13 0 3064 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_11 3844 114) (Block.part data8_12 0 3412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 3844 114 (by decide +kernel)) (Block.ok.part holds8_12 0 3412 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.part data8_11 315 3529)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_11 315 3529 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_10 635 3323) (Block.part data8_11 0 315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 635 3323 (by decide +kernel)) (Block.ok.part holds8_11 0 315 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_9 958 3000) (Block.part data8_10 0 635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 958 3000 (by decide +kernel)) (Block.ok.part holds8_10 0 635 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_8 1210 2748) (Block.part data8_9 0 958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1210 2748 (by decide +kernel)) (Block.ok.part holds8_9 0 958 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 1596 2362) (Block.part data8_8 0 1210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1596 2362 (by decide +kernel)) (Block.ok.part holds8_8 0 1210 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 1965 1993) (Block.part data8_7 0 1596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1965 1993 (by decide +kernel)) (Block.ok.part holds8_7 0 1596 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 2368 1590) (Block.part data8_6 0 1965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2368 1590 (by decide +kernel)) (Block.ok.part holds8_6 0 1965 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 2726 1232) (Block.part data8_5 0 2368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2726 1232 (by decide +kernel)) (Block.ok.part holds8_5 0 2368 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 3156 802) (Block.part data8_4 0 2726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3156 802 (by decide +kernel)) (Block.ok.part holds8_4 0 2726 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 3359 599) (Block.part data8_3 0 3156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3359 599 (by decide +kernel)) (Block.ok.part holds8_3 0 3156 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 3558 400) (Block.part data8_2 0 3359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3558 400 (by decide +kernel)) (Block.ok.part holds8_2 0 3359 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3790 168) (Block.part data8_1 0 3558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3790 168 (by decide +kernel)) (Block.ok.part holds8_1 0 3558 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3790 (by decide +kernel))

theorem holds6_35 : Block.ok 16 data6_35 :=
  Block.pass (b := (Block.add (Block.part data7_38 3483 492) data7_39)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_38 3483 492 (by decide +kernel)) holds7_39)

theorem holds6_34 : Block.ok 16 data6_34 :=
  Block.pass (b := (Block.add (Block.part data7_37 2941 1034) (Block.part data7_38 0 3483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_37 2941 1034 (by decide +kernel)) (Block.ok.part holds7_38 0 3483 (by decide +kernel)))

theorem holds6_33 : Block.ok 16 data6_33 :=
  Block.pass (b := (Block.add (Block.part data7_36 2598 1377) (Block.part data7_37 0 2941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_36 2598 1377 (by decide +kernel)) (Block.ok.part holds7_37 0 2941 (by decide +kernel)))

theorem holds6_32 : Block.ok 16 data6_32 :=
  Block.pass (b := (Block.add (Block.part data7_35 2211 1764) (Block.part data7_36 0 2598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_35 2211 1764 (by decide +kernel)) (Block.ok.part holds7_36 0 2598 (by decide +kernel)))

theorem holds6_31 : Block.ok 16 data6_31 :=
  Block.pass (b := (Block.add (Block.part data7_34 1751 2224) (Block.part data7_35 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_34 1751 2224 (by decide +kernel)) (Block.ok.part holds7_35 0 2211 (by decide +kernel)))

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_33 1154 2821) (Block.part data7_34 0 1751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_33 1154 2821 (by decide +kernel)) (Block.ok.part holds7_34 0 1751 (by decide +kernel)))

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_32 652 3323) (Block.part data7_33 0 1154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_32 652 3323 (by decide +kernel)) (Block.ok.part holds7_33 0 1154 (by decide +kernel)))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_31 76 3899) (Block.part data7_32 0 652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 76 3899 (by decide +kernel)) (Block.ok.part holds7_32 0 652 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_29 3682 293) (Block.add data7_30 (Block.part data7_31 0 76)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_29 3682 293 (by decide +kernel)) (Block.ok.add holds7_30 (Block.ok.part holds7_31 0 76 (by decide +kernel))))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_28 3235 740) (Block.part data7_29 0 3682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 3235 740 (by decide +kernel)) (Block.ok.part holds7_29 0 3682 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_27 2720 1255) (Block.part data7_28 0 3235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 2720 1255 (by decide +kernel)) (Block.ok.part holds7_28 0 3235 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_26 2289 1686) (Block.part data7_27 0 2720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 2289 1686 (by decide +kernel)) (Block.ok.part holds7_27 0 2720 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_25 1714 2261) (Block.part data7_26 0 2289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 1714 2261 (by decide +kernel)) (Block.ok.part holds7_26 0 2289 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_24 1286 2689) (Block.part data7_25 0 1714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 1286 2689 (by decide +kernel)) (Block.ok.part holds7_25 0 1714 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_23 724 3251) (Block.part data7_24 0 1286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 724 3251 (by decide +kernel)) (Block.ok.part holds7_24 0 1286 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_22 139 3836) (Block.part data7_23 0 724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 139 3836 (by decide +kernel)) (Block.ok.part holds7_23 0 724 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_20 3799 176) (Block.add data7_21 (Block.part data7_22 0 139)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 3799 176 (by decide +kernel)) (Block.ok.add holds7_21 (Block.ok.part holds7_22 0 139 (by decide +kernel))))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_19 3383 592) (Block.part data7_20 0 3799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 3383 592 (by decide +kernel)) (Block.ok.part holds7_20 0 3799 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_18 3279 696) (Block.part data7_19 0 3383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 3279 696 (by decide +kernel)) (Block.ok.part holds7_19 0 3383 (by decide +kernel)))
