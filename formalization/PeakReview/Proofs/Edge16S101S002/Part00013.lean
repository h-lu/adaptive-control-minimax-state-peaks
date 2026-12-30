module

public import PeakReview.Proofs.Edge16S101S002.Part00006

/-! Terminal root 16. The kernel checks every transition on 163,331 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.part data8_8 16 3103)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 16 3103 (by decide +kernel))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_7 748 3066) (Block.part data8_8 0 16))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 748 3066 (by decide +kernel)) (Block.ok.part holds8_8 0 16 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_6 1783 2032) (Block.part data8_7 0 748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1783 2032 (by decide +kernel)) (Block.ok.part holds8_7 0 748 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_5 2836 978) (Block.part data8_6 0 1783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2836 978 (by decide +kernel)) (Block.ok.part holds8_6 0 1783 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_5 122 2714)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 122 2714 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 1300 2515) (Block.part data8_5 0 122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1300 2515 (by decide +kernel)) (Block.ok.part holds8_5 0 122 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 2401 1413) (Block.part data8_4 0 1300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2401 1413 (by decide +kernel)) (Block.ok.part holds8_4 0 1300 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 3433 382) (Block.part data8_3 0 2401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3433 382 (by decide +kernel)) (Block.ok.part holds8_3 0 2401 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_2 573 2860)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 573 2860 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 1531 2283) (Block.part data8_2 0 573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1531 2283 (by decide +kernel)) (Block.ok.part holds8_2 0 573 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2576 1238) (Block.part data8_1 0 1531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2576 1238 (by decide +kernel)) (Block.ok.part holds8_1 0 1531 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2576)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2576 (by decide +kernel))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.part data7_18 490 3357)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_18 490 3357 (by decide +kernel))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_17 982 2865) (Block.part data7_18 0 490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 982 2865 (by decide +kernel)) (Block.ok.part holds7_18 0 490 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_16 1350 2497) (Block.part data7_17 0 982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1350 2497 (by decide +kernel)) (Block.ok.part holds7_17 0 982 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_15 1754 2093) (Block.part data7_16 0 1350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 1754 2093 (by decide +kernel)) (Block.ok.part holds7_16 0 1350 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_14 2141 1706) (Block.part data7_15 0 1754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2141 1706 (by decide +kernel)) (Block.ok.part holds7_15 0 1754 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_13 2486 1361) (Block.part data7_14 0 2141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2486 1361 (by decide +kernel)) (Block.ok.part holds7_14 0 2141 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_12 2754 1093) (Block.part data7_13 0 2486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 2754 1093 (by decide +kernel)) (Block.ok.part holds7_13 0 2486 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_11 3128 719) (Block.part data7_12 0 2754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 3128 719 (by decide +kernel)) (Block.ok.part holds7_12 0 2754 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_10 3620 227) (Block.part data7_11 0 3128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 3620 227 (by decide +kernel)) (Block.ok.part holds7_11 0 3128 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.part data7_10 268 3352)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_10 268 3352 (by decide +kernel))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_9 601 3246) (Block.part data7_10 0 268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 601 3246 (by decide +kernel)) (Block.ok.part holds7_10 0 268 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_8 1182 2665) (Block.part data7_9 0 601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 1182 2665 (by decide +kernel)) (Block.ok.part holds7_9 0 601 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 1867 1980) (Block.part data7_8 0 1182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1867 1980 (by decide +kernel)) (Block.ok.part holds7_8 0 1182 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 2465 1382) (Block.part data7_7 0 1867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2465 1382 (by decide +kernel)) (Block.ok.part holds7_7 0 1867 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 3121 726) (Block.part data7_6 0 2465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3121 726 (by decide +kernel)) (Block.ok.part holds7_6 0 2465 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_4 3714 133) (Block.part data7_5 0 3121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3714 133 (by decide +kernel)) (Block.ok.part holds7_5 0 3121 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_4 420 3294)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 420 3294 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 1065 2782) (Block.part data7_4 0 420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1065 2782 (by decide +kernel)) (Block.ok.part holds7_4 0 420 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1738 2109) (Block.part data7_3 0 1065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1738 2109 (by decide +kernel)) (Block.ok.part holds7_3 0 1065 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2395 1452) (Block.part data7_2 0 1738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2395 1452 (by decide +kernel)) (Block.ok.part holds7_2 0 1738 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3136 711) (Block.part data7_1 0 2395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3136 711 (by decide +kernel)) (Block.ok.part holds7_1 0 2395 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3136)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3136 (by decide +kernel))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_20 3256 622) data6_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 3256 622 (by decide +kernel)) holds6_21)

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_19 2675 1203) (Block.part data6_20 0 3256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 2675 1203 (by decide +kernel)) (Block.ok.part holds6_20 0 3256 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_18 2200 1678) (Block.part data6_19 0 2675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2200 1678 (by decide +kernel)) (Block.ok.part holds6_19 0 2675 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_17 1914 1964) (Block.part data6_18 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1914 1964 (by decide +kernel)) (Block.ok.part holds6_18 0 2200 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_16 1584 2294) (Block.part data6_17 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1584 2294 (by decide +kernel)) (Block.ok.part holds6_17 0 1914 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_15 1288 2590) (Block.part data6_16 0 1584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 1288 2590 (by decide +kernel)) (Block.ok.part holds6_16 0 1584 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_14 883 2995) (Block.part data6_15 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 883 2995 (by decide +kernel)) (Block.ok.part holds6_15 0 1288 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 547 3331) (Block.part data6_14 0 883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 547 3331 (by decide +kernel)) (Block.ok.part holds6_14 0 883 (by decide +kernel)))
