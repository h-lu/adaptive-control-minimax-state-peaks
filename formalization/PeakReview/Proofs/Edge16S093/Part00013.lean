module

public import PeakReview.Proofs.Edge16S093.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,856 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_31 : Block.ok 16 data26_31 :=
  Block.pass (b := (Block.add (Block.part data27_23 2132 1842) (Block.part data27_24 0 1615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_23 2132 1842 (by decide +kernel)) (Block.ok.part holds27_24 0 1615 (by decide +kernel)))

theorem holds26_30 : Block.ok 16 data26_30 :=
  Block.pass (b := (Block.add (Block.part data27_22 2699 1274) (Block.part data27_23 0 2132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_22 2699 1274 (by decide +kernel)) (Block.ok.part holds27_23 0 2132 (by decide +kernel)))

theorem holds26_29 : Block.ok 16 data26_29 :=
  Block.pass (b := (Block.add (Block.part data27_21 3310 664) (Block.part data27_22 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_21 3310 664 (by decide +kernel)) (Block.ok.part holds27_22 0 2699 (by decide +kernel)))

theorem holds26_28 : Block.ok 16 data26_28 :=
  Block.pass (b := (Block.add (Block.part data27_20 3750 224) (Block.part data27_21 0 3310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_20 3750 224 (by decide +kernel)) (Block.ok.part holds27_21 0 3310 (by decide +kernel)))

theorem holds26_27 : Block.ok 16 data26_27 :=
  Block.pass (b := (Block.part data27_20 392 3358)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_20 392 3358 (by decide +kernel))

theorem holds26_26 : Block.ok 16 data26_26 :=
  Block.pass (b := (Block.add (Block.part data27_19 1016 2958) (Block.part data27_20 0 392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_19 1016 2958 (by decide +kernel)) (Block.ok.part holds27_20 0 392 (by decide +kernel)))

theorem holds26_25 : Block.ok 16 data26_25 :=
  Block.pass (b := (Block.add (Block.part data27_18 1662 2312) (Block.part data27_19 0 1016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_18 1662 2312 (by decide +kernel)) (Block.ok.part holds27_19 0 1016 (by decide +kernel)))

theorem holds26_24 : Block.ok 16 data26_24 :=
  Block.pass (b := (Block.add (Block.part data27_17 2239 1735) (Block.part data27_18 0 1662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_17 2239 1735 (by decide +kernel)) (Block.ok.part holds27_18 0 1662 (by decide +kernel)))

theorem holds26_23 : Block.ok 16 data26_23 :=
  Block.pass (b := (Block.add (Block.part data27_16 2847 1127) (Block.part data27_17 0 2239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_16 2847 1127 (by decide +kernel)) (Block.ok.part holds27_17 0 2239 (by decide +kernel)))

theorem holds26_22 : Block.ok 16 data26_22 :=
  Block.pass (b := (Block.add (Block.part data27_15 3347 627) (Block.part data27_16 0 2847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 3347 627 (by decide +kernel)) (Block.ok.part holds27_16 0 2847 (by decide +kernel)))

theorem holds26_21 : Block.ok 16 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_14 3926 48) (Block.part data27_15 0 3347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 3926 48 (by decide +kernel)) (Block.ok.part holds27_15 0 3347 (by decide +kernel)))

theorem holds26_20 : Block.ok 16 data26_20 :=
  Block.pass (b := (Block.part data27_14 522 3404)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_14 522 3404 (by decide +kernel))

theorem holds26_19 : Block.ok 16 data26_19 :=
  Block.pass (b := (Block.add (Block.part data27_13 1229 2745) (Block.part data27_14 0 522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 1229 2745 (by decide +kernel)) (Block.ok.part holds27_14 0 522 (by decide +kernel)))

theorem holds26_18 : Block.ok 16 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_12 2073 1901) (Block.part data27_13 0 1229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_12 2073 1901 (by decide +kernel)) (Block.ok.part holds27_13 0 1229 (by decide +kernel)))

theorem holds26_17 : Block.ok 16 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_11 2895 1078) (Block.part data27_12 0 2073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 2895 1078 (by decide +kernel)) (Block.ok.part holds27_12 0 2073 (by decide +kernel)))

theorem holds26_16 : Block.ok 16 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_10 3897 77) (Block.part data27_11 0 2895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 3897 77 (by decide +kernel)) (Block.ok.part holds27_11 0 2895 (by decide +kernel)))

theorem holds26_15 : Block.ok 16 data26_15 :=
  Block.pass (b := (Block.part data27_10 1041 2856)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_10 1041 2856 (by decide +kernel))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_9 2400 1574) (Block.part data27_10 0 1041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 2400 1574 (by decide +kernel)) (Block.ok.part holds27_10 0 1041 (by decide +kernel)))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.part data27_9 1 2399)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_9 1 2399 (by decide +kernel))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_8 1484 2490) (Block.part data27_9 0 1))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 1484 2490 (by decide +kernel)) (Block.ok.part holds27_9 0 1 (by decide +kernel)))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_7 2728 1246) (Block.part data27_8 0 1484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 2728 1246 (by decide +kernel)) (Block.ok.part holds27_8 0 1484 (by decide +kernel)))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_6 3558 416) (Block.part data27_7 0 2728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 3558 416 (by decide +kernel)) (Block.ok.part holds27_7 0 2728 (by decide +kernel)))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.part data27_6 491 3067)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_6 491 3067 (by decide +kernel))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_5 1913 2061) (Block.part data27_6 0 491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 1913 2061 (by decide +kernel)) (Block.ok.part holds27_6 0 491 (by decide +kernel)))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_4 3507 467) (Block.part data27_5 0 1913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 3507 467 (by decide +kernel)) (Block.ok.part holds27_5 0 1913 (by decide +kernel)))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.part data27_4 1078 2429)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_4 1078 2429 (by decide +kernel))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_3 2656 1318) (Block.part data27_4 0 1078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 2656 1318 (by decide +kernel)) (Block.ok.part holds27_4 0 1078 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.part data27_3 22 2634)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_3 22 2634 (by decide +kernel))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_2 568 3406) (Block.part data27_3 0 22))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 568 3406 (by decide +kernel)) (Block.ok.part holds27_3 0 22 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 1284 2690) (Block.part data27_2 0 568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 1284 2690 (by decide +kernel)) (Block.ok.part holds27_2 0 568 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 2373 1600) (Block.part data27_1 0 1284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 2373 1600 (by decide +kernel)) (Block.ok.part holds27_1 0 1284 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 2373)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 2373 (by decide +kernel))

theorem holds25_42 : Block.ok 16 data25_42 :=
  Block.pass (b := (Block.add (Block.part data26_39 3217 781) data26_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_39 3217 781 (by decide +kernel)) holds26_40)

theorem holds25_41 : Block.ok 16 data25_41 :=
  Block.pass (b := (Block.add (Block.part data26_38 2448 1550) (Block.part data26_39 0 3217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_38 2448 1550 (by decide +kernel)) (Block.ok.part holds26_39 0 3217 (by decide +kernel)))

theorem holds25_40 : Block.ok 16 data25_40 :=
  Block.pass (b := (Block.add (Block.part data26_37 1878 2120) (Block.part data26_38 0 2448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_37 1878 2120 (by decide +kernel)) (Block.ok.part holds26_38 0 2448 (by decide +kernel)))

theorem holds25_39 : Block.ok 16 data25_39 :=
  Block.pass (b := (Block.add (Block.part data26_36 1345 2653) (Block.part data26_37 0 1878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_36 1345 2653 (by decide +kernel)) (Block.ok.part holds26_37 0 1878 (by decide +kernel)))

theorem holds25_38 : Block.ok 16 data25_38 :=
  Block.pass (b := (Block.add (Block.part data26_35 1015 2983) (Block.part data26_36 0 1345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_35 1015 2983 (by decide +kernel)) (Block.ok.part holds26_36 0 1345 (by decide +kernel)))

theorem holds25_37 : Block.ok 16 data25_37 :=
  Block.pass (b := (Block.add (Block.part data26_34 537 3461) (Block.part data26_35 0 1015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_34 537 3461 (by decide +kernel)) (Block.ok.part holds26_35 0 1015 (by decide +kernel)))

theorem holds25_36 : Block.ok 16 data25_36 :=
  Block.pass (b := (Block.add (Block.part data26_33 297 3701) (Block.part data26_34 0 537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_33 297 3701 (by decide +kernel)) (Block.ok.part holds26_34 0 537 (by decide +kernel)))

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.add (Block.part data26_32 83 3915) (Block.part data26_33 0 297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_32 83 3915 (by decide +kernel)) (Block.ok.part holds26_33 0 297 (by decide +kernel)))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.add (Block.part data26_30 3802 197) (Block.add data26_31 (Block.part data26_32 0 83)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_30 3802 197 (by decide +kernel)) (Block.ok.add holds26_31 (Block.ok.part holds26_32 0 83 (by decide +kernel))))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part data26_29 3522 476) (Block.part data26_30 0 3802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_29 3522 476 (by decide +kernel)) (Block.ok.part holds26_30 0 3802 (by decide +kernel)))
