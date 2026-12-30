module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S078S003.Data

/-! Terminal root 16. The kernel checks every transition on 157,991 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S003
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

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 436 316)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 436 316 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 436)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 436 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 941 1575)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 941 1575 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 2301 215) (Block.part data7_1 0 941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2301 215 (by decide +kernel)) (Block.ok.part holds7_1 0 941 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1229 1072)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1229 1072 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1229)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1229 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_3 945 2470)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 945 2470 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 2258 1157) (Block.part data6_3 0 945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2258 1157 (by decide +kernel)) (Block.ok.part holds6_3 0 945 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_2 220 2038)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 220 2038 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 1270 2145) (Block.part data6_2 0 220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1270 2145 (by decide +kernel)) (Block.ok.part holds6_2 0 220 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2304 1110) (Block.part data6_1 0 1270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2304 1110 (by decide +kernel)) (Block.ok.part holds6_1 0 1270 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2304)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2304 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_5 1034 2798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 1034 2798 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_4 2139 1692) (Block.part data5_5 0 1034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2139 1692 (by decide +kernel)) (Block.ok.part holds5_5 0 1034 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_3 3538 293) (Block.part data5_4 0 2139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3538 293 (by decide +kernel)) (Block.ok.part holds5_4 0 2139 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_3 1171 2367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 1171 2367 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 2480 1351) (Block.part data5_3 0 1171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2480 1351 (by decide +kernel)) (Block.ok.part holds5_3 0 1171 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 3718 113) (Block.part data5_2 0 2480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3718 113 (by decide +kernel)) (Block.ok.part holds5_2 0 2480 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 1145 2573)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1145 2573 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2569 1262) (Block.part data5_1 0 1145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2569 1262 (by decide +kernel)) (Block.ok.part holds5_1 0 1145 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2569)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2569 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.part data4_8 278 3447)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_8 278 3447 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_7 602 3122) (Block.part data4_8 0 278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 602 3122 (by decide +kernel)) (Block.ok.part holds4_8 0 278 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 921 2804) (Block.part data4_7 0 602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 921 2804 (by decide +kernel)) (Block.ok.part holds4_7 0 602 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 1288 2436) (Block.part data4_6 0 921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1288 2436 (by decide +kernel)) (Block.ok.part holds4_6 0 921 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 1736 1989) (Block.part data4_5 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1736 1989 (by decide +kernel)) (Block.ok.part holds4_5 0 1288 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 2261 1463) (Block.part data4_4 0 1736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2261 1463 (by decide +kernel)) (Block.ok.part holds4_4 0 1736 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2686 1039) (Block.part data4_3 0 2261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2686 1039 (by decide +kernel)) (Block.ok.part holds4_3 0 2261 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3163 561) (Block.part data4_2 0 2686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3163 561 (by decide +kernel)) (Block.ok.part holds4_2 0 2686 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3537 187) (Block.part data4_1 0 3163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3537 187 (by decide +kernel)) (Block.ok.part holds4_1 0 3163 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3537)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3537 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_9 690 3058)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_9 690 3058 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 1283 2465) (Block.part data3_9 0 690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1283 2465 (by decide +kernel)) (Block.ok.part holds3_9 0 690 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 1697 2051) (Block.part data3_8 0 1283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1697 2051 (by decide +kernel)) (Block.ok.part holds3_8 0 1283 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 1921 1826) (Block.part data3_7 0 1697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1921 1826 (by decide +kernel)) (Block.ok.part holds3_7 0 1697 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 2103 1645) (Block.part data3_6 0 1921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2103 1645 (by decide +kernel)) (Block.ok.part holds3_6 0 1921 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 2540 1208) (Block.part data3_5 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2540 1208 (by decide +kernel)) (Block.ok.part holds3_5 0 2103 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 2968 779) (Block.part data3_4 0 2540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2968 779 (by decide +kernel)) (Block.ok.part holds3_4 0 2540 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 3285 463) (Block.part data3_3 0 2968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3285 463 (by decide +kernel)) (Block.ok.part holds3_3 0 2968 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3529 219) (Block.part data3_2 0 3285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3529 219 (by decide +kernel)) (Block.ok.part holds3_2 0 3285 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3638 109) (Block.part data3_1 0 3529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3638 109 (by decide +kernel)) (Block.ok.part holds3_1 0 3529 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3638)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3638 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.part data2_10 84 3589)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 84 3589 (by decide +kernel))
