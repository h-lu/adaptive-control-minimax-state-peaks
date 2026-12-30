module

public import PeakReview.Proofs.Edge16S080.Part00069

/-! Terminal root 16. The kernel checks every transition on 166,726 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_25 3829 140) (Block.add data17_26 (Block.part data17_27 0 1440)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 3829 140 (by decide +kernel)) (Block.ok.add holds17_26 (Block.ok.part holds17_27 0 1440 (by decide +kernel))))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_24 2281 1689) (Block.part data17_25 0 3829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2281 1689 (by decide +kernel)) (Block.ok.part holds17_25 0 3829 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_23 689 3281) (Block.part data17_24 0 2281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 689 3281 (by decide +kernel)) (Block.ok.part holds17_24 0 2281 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_21 3101 869) (Block.add data17_22 (Block.part data17_23 0 689)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 3101 869 (by decide +kernel)) (Block.ok.add holds17_22 (Block.ok.part holds17_23 0 689 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_20 1499 2470) (Block.part data17_21 0 3101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 1499 2470 (by decide +kernel)) (Block.ok.part holds17_21 0 3101 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 3912 57) (Block.add data17_19 (Block.part data17_20 0 1499)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 3912 57 (by decide +kernel)) (Block.ok.add holds17_19 (Block.ok.part holds17_20 0 1499 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_17 2302 1668) (Block.part data17_18 0 3912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 2302 1668 (by decide +kernel)) (Block.ok.part holds17_18 0 3912 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_16 769 3201) (Block.part data17_17 0 2302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 769 3201 (by decide +kernel)) (Block.ok.part holds17_17 0 2302 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 3206 764) (Block.add data17_15 (Block.part data17_16 0 769)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 3206 764 (by decide +kernel)) (Block.ok.add holds17_15 (Block.ok.part holds17_16 0 769 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 1687 2282) (Block.part data17_14 0 3206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1687 2282 (by decide +kernel)) (Block.ok.part holds17_14 0 3206 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_12 240 3730) (Block.part data17_13 0 1687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 240 3730 (by decide +kernel)) (Block.ok.part holds17_13 0 1687 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 2687 1283) (Block.add data17_11 (Block.part data17_12 0 240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2687 1283 (by decide +kernel)) (Block.ok.add holds17_11 (Block.ok.part holds17_12 0 240 (by decide +kernel))))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 1328 2641) (Block.part data17_10 0 2687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1328 2641 (by decide +kernel)) (Block.ok.part holds17_10 0 2687 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 3958 12) (Block.add data17_8 (Block.part data17_9 0 1328)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3958 12 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 1328 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 2570 1399) (Block.part data17_7 0 3958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2570 1399 (by decide +kernel)) (Block.ok.part holds17_7 0 3958 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 1281 2689) (Block.part data17_6 0 2570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1281 2689 (by decide +kernel)) (Block.ok.part holds17_6 0 2570 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3934 36) (Block.add data17_4 (Block.part data17_5 0 1281)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3934 36 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 1281 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2628 1341) (Block.part data17_3 0 3934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2628 1341 (by decide +kernel)) (Block.ok.part holds17_3 0 3934 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1388 2582) (Block.part data17_2 0 2628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1388 2582 (by decide +kernel)) (Block.ok.part holds17_2 0 2628 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1388 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_28 2325 1659) data16_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 2325 1659 (by decide +kernel)) holds16_29)

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_27 737 3246) (Block.part data16_28 0 2325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 737 3246 (by decide +kernel)) (Block.ok.part holds16_28 0 2325 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_25 3032 951) (Block.add data16_26 (Block.part data16_27 0 737)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 3032 951 (by decide +kernel)) (Block.ok.add holds16_26 (Block.ok.part holds16_27 0 737 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_24 1322 2662) (Block.part data16_25 0 3032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 1322 2662 (by decide +kernel)) (Block.ok.part holds16_25 0 3032 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_22 3613 371) (Block.add data16_23 (Block.part data16_24 0 1322)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 3613 371 (by decide +kernel)) (Block.ok.add holds16_23 (Block.ok.part holds16_24 0 1322 (by decide +kernel))))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_21 1900 2084) (Block.part data16_22 0 3613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 1900 2084 (by decide +kernel)) (Block.ok.part holds16_22 0 3613 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_20 202 3781) (Block.part data16_21 0 1900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 202 3781 (by decide +kernel)) (Block.ok.part holds16_21 0 1900 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 2339 1644) (Block.add data16_19 (Block.part data16_20 0 202)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2339 1644 (by decide +kernel)) (Block.ok.add holds16_19 (Block.ok.part holds16_20 0 202 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 528 3456) (Block.part data16_18 0 2339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 528 3456 (by decide +kernel)) (Block.ok.part holds16_18 0 2339 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 2783 1201) (Block.add data16_16 (Block.part data16_17 0 528)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2783 1201 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 528 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 1006 2978) (Block.part data16_15 0 2783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1006 2978 (by decide +kernel)) (Block.ok.part holds16_15 0 2783 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 3284 700) (Block.add data16_13 (Block.part data16_14 0 1006)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 3284 700 (by decide +kernel)) (Block.ok.add holds16_13 (Block.ok.part holds16_14 0 1006 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 1563 2420) (Block.part data16_12 0 3284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1563 2420 (by decide +kernel)) (Block.ok.part holds16_12 0 3284 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 3847 136) (Block.add data16_10 (Block.part data16_11 0 1563)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 3847 136 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 1563 (by decide +kernel))))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 2200 1784) (Block.part data16_9 0 3847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2200 1784 (by decide +kernel)) (Block.ok.part holds16_9 0 3847 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 470 3514) (Block.part data16_8 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 470 3514 (by decide +kernel)) (Block.ok.part holds16_8 0 2200 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 2818 1166) (Block.add data16_6 (Block.part data16_7 0 470)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2818 1166 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 470 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1141 2842) (Block.part data16_5 0 2818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1141 2842 (by decide +kernel)) (Block.ok.part holds16_5 0 2818 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3455 528) (Block.add data16_3 (Block.part data16_4 0 1141)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3455 528 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1141 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1741 2243) (Block.part data16_2 0 3455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1741 2243 (by decide +kernel)) (Block.ok.part holds16_2 0 3455 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1741 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_19 2671 1286) data15_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2671 1286 (by decide +kernel)) holds15_20)
