module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S014S000.Data

/-! Terminal root 20. The kernel checks every transition on 163,529 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.part data8_0 2242 1202)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 2242 1202 (by decide +kernel))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.part data8_0 906 1336)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 906 1336 (by decide +kernel))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 906)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 906 (by decide +kernel))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.part data7_2 417 2558)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 417 2558 (by decide +kernel))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 885 2090) (Block.part data7_2 0 417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 885 2090 (by decide +kernel)) (Block.ok.part holds7_2 0 417 (by decide +kernel)))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 1883 1092) (Block.part data7_1 0 885))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 1883 1092 (by decide +kernel)) (Block.ok.part holds7_1 0 885 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1883)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1883 (by decide +kernel))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.part data6_3 171 3378)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 171 3378 (by decide +kernel))

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 721 2828) (Block.part data6_3 0 171))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 721 2828 (by decide +kernel)) (Block.ok.part holds6_3 0 171 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 1336 2213) (Block.part data6_2 0 721))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1336 2213 (by decide +kernel)) (Block.ok.part holds6_2 0 721 (by decide +kernel)))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2372 1177) (Block.part data6_1 0 1336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2372 1177 (by decide +kernel)) (Block.ok.part holds6_1 0 1336 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2372)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2372 (by decide +kernel))

theorem holds4_6 : Block.ok 20 data4_6 :=
  Block.pass (b := (Block.part data5_4 629 3351)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 629 3351 (by decide +kernel))

theorem holds4_5 : Block.ok 20 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 1471 2508) (Block.part data5_4 0 629))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1471 2508 (by decide +kernel)) (Block.ok.part holds5_4 0 629 (by decide +kernel)))

theorem holds4_4 : Block.ok 20 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 2315 1664) (Block.part data5_3 0 1471))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2315 1664 (by decide +kernel)) (Block.ok.part holds5_3 0 1471 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 3155 824) (Block.part data5_2 0 2315))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3155 824 (by decide +kernel)) (Block.ok.part holds5_2 0 2315 (by decide +kernel)))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.part data5_1 453 2702)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 453 2702 (by decide +kernel))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2166 1813) (Block.part data5_1 0 453))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2166 1813 (by decide +kernel)) (Block.ok.part holds5_1 0 453 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2166)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2166 (by decide +kernel))

theorem holds3_6 : Block.ok 20 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 3226 244) data4_6)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3226 244 (by decide +kernel)) holds4_6)

theorem holds3_5 : Block.ok 20 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 3018 452) (Block.part data4_5 0 3226))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3018 452 (by decide +kernel)) (Block.ok.part holds4_5 0 3226 (by decide +kernel)))

theorem holds3_4 : Block.ok 20 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 2867 603) (Block.part data4_4 0 3018))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2867 603 (by decide +kernel)) (Block.ok.part holds4_4 0 3018 (by decide +kernel)))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2558 912) (Block.part data4_3 0 2867))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2558 912 (by decide +kernel)) (Block.ok.part holds4_3 0 2867 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2525 945) (Block.part data4_2 0 2558))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2525 945 (by decide +kernel)) (Block.ok.part holds4_2 0 2558 (by decide +kernel)))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3009 461) (Block.part data4_1 0 2525))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3009 461 (by decide +kernel)) (Block.ok.part holds4_1 0 2525 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3009)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3009 (by decide +kernel))

theorem holds2_7 : Block.ok 20 data2_7 :=
  Block.pass (b := (Block.part data3_6 259 3702)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 259 3702 (by decide +kernel))

theorem holds2_6 : Block.ok 20 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 485 3476) (Block.part data3_6 0 259))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 485 3476 (by decide +kernel)) (Block.ok.part holds3_6 0 259 (by decide +kernel)))

theorem holds2_5 : Block.ok 20 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 849 3112) (Block.part data3_5 0 485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 849 3112 (by decide +kernel)) (Block.ok.part holds3_5 0 485 (by decide +kernel)))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 1438 2523) (Block.part data3_4 0 849))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1438 2523 (by decide +kernel)) (Block.ok.part holds3_4 0 849 (by decide +kernel)))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 2035 1926) (Block.part data3_3 0 1438))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2035 1926 (by decide +kernel)) (Block.ok.part holds3_3 0 1438 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 2605 1356) (Block.part data3_2 0 2035))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2605 1356 (by decide +kernel)) (Block.ok.part holds3_2 0 2035 (by decide +kernel)))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3216 744) (Block.part data3_1 0 2605))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3216 744 (by decide +kernel)) (Block.ok.part holds3_1 0 2605 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3216)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3216 (by decide +kernel))

theorem holds1_9 : Block.ok 20 data1_9 :=
  Block.pass (b := (Block.part data2_7 514 3328)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_7 514 3328 (by decide +kernel))

theorem holds1_8 : Block.ok 20 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 1206 2635) (Block.part data2_7 0 514))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1206 2635 (by decide +kernel)) (Block.ok.part holds2_7 0 514 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 1631 2211) (Block.part data2_6 0 1206))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1631 2211 (by decide +kernel)) (Block.ok.part holds2_6 0 1206 (by decide +kernel)))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 2300 1541) (Block.part data2_5 0 1631))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2300 1541 (by decide +kernel)) (Block.ok.part holds2_5 0 1631 (by decide +kernel)))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_3 3096 745) (Block.part data2_4 0 2300))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3096 745 (by decide +kernel)) (Block.ok.part holds2_4 0 2300 (by decide +kernel)))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.part data2_3 78 3018)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 78 3018 (by decide +kernel))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 1031 2811) (Block.part data2_3 0 78))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1031 2811 (by decide +kernel)) (Block.ok.part holds2_3 0 78 (by decide +kernel)))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 1948 1893) (Block.part data2_2 0 1031))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1948 1893 (by decide +kernel)) (Block.ok.part holds2_2 0 1031 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2850 991) (Block.part data2_1 0 1948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2850 991 (by decide +kernel)) (Block.ok.part holds2_1 0 1948 (by decide +kernel)))
