module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S096S004.Data

/-! Terminal root 16. The kernel checks every transition on 163,526 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_0 1971 890)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1971 890 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 838 1133)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 838 1133 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 838)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 838 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_2 1683 1035)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1683 1035 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_2 275 1408)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 275 1408 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 1329 1388) (Block.part data7_2 0 275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1329 1388 (by decide +kernel)) (Block.ok.part holds7_2 0 275 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 2534 183) (Block.part data7_1 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2534 183 (by decide +kernel)) (Block.ok.part holds7_1 0 1329 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1171 1363)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1171 1363 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1171)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1171 (by decide +kernel))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.part data6_5 1853 1945)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 1853 1945 (by decide +kernel))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_4 3723 75) (Block.part data6_5 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3723 75 (by decide +kernel)) (Block.ok.part holds6_5 0 1853 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.part data6_4 1651 2072)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 1651 2072 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_3 3254 544) (Block.part data6_4 0 1651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3254 544 (by decide +kernel)) (Block.ok.part holds6_4 0 1651 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_3 1239 2015)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 1239 2015 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_2 2887 911) (Block.part data6_3 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2887 911 (by decide +kernel)) (Block.ok.part holds6_3 0 1239 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_2 708 2179)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 708 2179 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 2484 1314) (Block.part data6_2 0 708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2484 1314 (by decide +kernel)) (Block.ok.part holds6_2 0 708 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 326 2158)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 326 2158 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1954 1844) (Block.part data6_1 0 326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1954 1844 (by decide +kernel)) (Block.ok.part holds6_1 0 326 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1954)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1954 (by decide +kernel))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.part data5_10 1216 2718)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_10 1216 2718 (by decide +kernel))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_9 2491 1442) (Block.part data5_10 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 2491 1442 (by decide +kernel)) (Block.ok.part holds5_10 0 1216 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_8 3632 301) (Block.part data5_9 0 2491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3632 301 (by decide +kernel)) (Block.ok.part holds5_9 0 2491 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.part data5_8 799 2833)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_8 799 2833 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_7 1813 2120) (Block.part data5_8 0 799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1813 2120 (by decide +kernel)) (Block.ok.part holds5_8 0 799 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_6 2879 1054) (Block.part data5_7 0 1813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2879 1054 (by decide +kernel)) (Block.ok.part holds5_7 0 1813 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_5 3711 223) (Block.part data5_6 0 2879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3711 223 (by decide +kernel)) (Block.ok.part holds5_6 0 2879 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_5 620 3091)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 620 3091 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 1470 2463) (Block.part data5_5 0 620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1470 2463 (by decide +kernel)) (Block.ok.part holds5_5 0 620 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 2542 1391) (Block.part data5_4 0 1470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2542 1391 (by decide +kernel)) (Block.ok.part holds5_4 0 1470 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 3672 261) (Block.part data5_3 0 2542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3672 261 (by decide +kernel)) (Block.ok.part holds5_3 0 2542 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_2 793 2879)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 793 2879 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1844 2089) (Block.part data5_2 0 793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1844 2089 (by decide +kernel)) (Block.ok.part holds5_2 0 793 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2875 1058) (Block.part data5_1 0 1844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2875 1058 (by decide +kernel)) (Block.ok.part holds5_1 0 1844 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2875)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2875 (by decide +kernel))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.part data4_14 1007 2867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_14 1007 2867 (by decide +kernel))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_13 1843 2030) (Block.part data4_14 0 1007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 1843 2030 (by decide +kernel)) (Block.ok.part holds4_14 0 1007 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_12 2646 1227) (Block.part data4_13 0 1843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 2646 1227 (by decide +kernel)) (Block.ok.part holds4_13 0 1843 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_11 3411 462) (Block.part data4_12 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 3411 462 (by decide +kernel)) (Block.ok.part holds4_12 0 2646 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_11 187 3224)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_11 187 3224 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_10 794 3079) (Block.part data4_11 0 187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 794 3079 (by decide +kernel)) (Block.ok.part holds4_11 0 187 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_9 1476 2398) (Block.part data4_10 0 794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1476 2398 (by decide +kernel)) (Block.ok.part holds4_10 0 794 (by decide +kernel)))
