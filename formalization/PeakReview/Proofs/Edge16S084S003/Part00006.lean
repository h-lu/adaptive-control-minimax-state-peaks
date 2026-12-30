module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S084S003.Data

/-! Terminal root 16. The kernel checks every transition on 163,937 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_0 2030 1013)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 2030 1013 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1148 882)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1148 882 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1148)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1148 (by decide +kernel))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_2 2695 1240)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 2695 1240 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_2 1110 1585)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 1110 1585 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_1 3707 228) (Block.part data8_2 0 1110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3707 228 (by decide +kernel)) (Block.ok.part holds8_2 0 1110 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_1 2541 1166)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 2541 1166 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_1 1429 1112)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1429 1112 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_1 219 1210)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 219 1210 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_0 2806 1129) (Block.part data8_1 0 219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2806 1129 (by decide +kernel)) (Block.ok.part holds8_1 0 219 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1410 1396)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1410 1396 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1410)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1410 (by decide +kernel))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.part data7_8 1453 2336)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_8 1453 2336 (by decide +kernel))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_7 3092 696) (Block.part data7_8 0 1453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3092 696 (by decide +kernel)) (Block.ok.part holds7_8 0 1453 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.part data7_7 754 2338)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 754 2338 (by decide +kernel))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_6 2238 1551) (Block.part data7_7 0 754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2238 1551 (by decide +kernel)) (Block.ok.part holds7_7 0 754 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_5 3639 149) (Block.part data7_6 0 2238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3639 149 (by decide +kernel)) (Block.ok.part holds7_6 0 2238 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.part data7_5 1563 2076)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 1563 2076 (by decide +kernel))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_4 3320 469) (Block.part data7_5 0 1563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3320 469 (by decide +kernel)) (Block.ok.part holds7_5 0 1563 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.part data7_4 1249 2071)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 1249 2071 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_3 3050 738) (Block.part data7_4 0 1249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3050 738 (by decide +kernel)) (Block.ok.part holds7_4 0 1249 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_3 1137 1913)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 1137 1913 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_2 2962 827) (Block.part data7_3 0 1137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2962 827 (by decide +kernel)) (Block.ok.part holds7_3 0 1137 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_2 848 2114)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 848 2114 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 2645 1143) (Block.part data7_2 0 848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2645 1143 (by decide +kernel)) (Block.ok.part holds7_2 0 848 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 693 1952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 693 1952 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2414 1374) (Block.part data7_1 0 693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2414 1374 (by decide +kernel)) (Block.ok.part holds7_1 0 693 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2414 (by decide +kernel))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.part data6_15 69 3812)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_15 69 3812 (by decide +kernel))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_14 591 3289) (Block.part data6_15 0 69))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 591 3289 (by decide +kernel)) (Block.ok.part holds6_15 0 69 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_13 1226 2654) (Block.part data6_14 0 591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 1226 2654 (by decide +kernel)) (Block.ok.part holds6_14 0 591 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_12 1753 2127) (Block.part data6_13 0 1226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 1753 2127 (by decide +kernel)) (Block.ok.part holds6_13 0 1226 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_11 2262 1619) (Block.part data6_12 0 1753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 2262 1619 (by decide +kernel)) (Block.ok.part holds6_12 0 1753 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_10 2876 1004) (Block.part data6_11 0 2262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2876 1004 (by decide +kernel)) (Block.ok.part holds6_11 0 2262 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_9 3722 158) (Block.part data6_10 0 2876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 3722 158 (by decide +kernel)) (Block.ok.part holds6_10 0 2876 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.part data6_9 895 2827)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_9 895 2827 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_8 1892 1988) (Block.part data6_9 0 895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1892 1988 (by decide +kernel)) (Block.ok.part holds6_9 0 895 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_7 2865 1016) (Block.part data6_8 0 1892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 2865 1016 (by decide +kernel)) (Block.ok.part holds6_8 0 1892 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.part data6_7 54 2811)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_7 54 2811 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_6 941 2939) (Block.part data6_7 0 54))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 941 2939 (by decide +kernel)) (Block.ok.part holds6_7 0 54 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_5 1671 2209) (Block.part data6_6 0 941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1671 2209 (by decide +kernel)) (Block.ok.part holds6_6 0 941 (by decide +kernel)))
