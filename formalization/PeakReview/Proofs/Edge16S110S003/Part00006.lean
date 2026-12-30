module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S003.Data

/-! Terminal root 16. The kernel checks every transition on 164,784 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 470 664)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 470 664 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 470)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 470 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 806 1600)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 806 1600 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 1922 484) (Block.part data10_1 0 806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 1922 484 (by decide +kernel)) (Block.ok.part holds10_1 0 806 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 934 988)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 934 988 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 934)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 934 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_3 1216 2348)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 1216 2348 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_2 2653 910) (Block.part data9_3 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2653 910 (by decide +kernel)) (Block.ok.part holds9_3 0 1216 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_2 565 2088)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 565 2088 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 2148 1415) (Block.part data9_2 0 565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2148 1415 (by decide +kernel)) (Block.ok.part holds9_2 0 565 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 399 1749)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 399 1749 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2062 1501) (Block.part data9_1 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2062 1501 (by decide +kernel)) (Block.ok.part holds9_1 0 399 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2062)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2062 (by decide +kernel))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.part data8_6 1258 2702)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 1258 2702 (by decide +kernel))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_5 2543 1416) (Block.part data8_6 0 1258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2543 1416 (by decide +kernel)) (Block.ok.part holds8_6 0 1258 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_5 82 2461)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 82 2461 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_4 1649 2310) (Block.part data8_5 0 82))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1649 2310 (by decide +kernel)) (Block.ok.part holds8_5 0 82 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_3 3210 749) (Block.part data8_4 0 1649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3210 749 (by decide +kernel)) (Block.ok.part holds8_4 0 1649 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_3 630 2580)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 630 2580 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 2171 1788) (Block.part data8_3 0 630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2171 1788 (by decide +kernel)) (Block.ok.part holds8_3 0 630 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 3837 122) (Block.part data8_2 0 2171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3837 122 (by decide +kernel)) (Block.ok.part holds8_2 0 2171 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 1493 2344)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1493 2344 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2703 1256) (Block.part data8_1 0 1493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2703 1256 (by decide +kernel)) (Block.ok.part holds8_1 0 1493 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2703)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2703 (by decide +kernel))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.part data7_10 646 3193)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_10 646 3193 (by decide +kernel))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_9 1418 2421) (Block.part data7_10 0 646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 1418 2421 (by decide +kernel)) (Block.ok.part holds7_10 0 646 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_8 2268 1571) (Block.part data7_9 0 1418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2268 1571 (by decide +kernel)) (Block.ok.part holds7_9 0 1418 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_7 3265 574) (Block.part data7_8 0 2268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3265 574 (by decide +kernel)) (Block.ok.part holds7_8 0 2268 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.part data7_7 322 2943)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 322 2943 (by decide +kernel))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 1185 2654) (Block.part data7_7 0 322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 1185 2654 (by decide +kernel)) (Block.ok.part holds7_7 0 322 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 1948 1891) (Block.part data7_6 0 1185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 1948 1891 (by decide +kernel)) (Block.ok.part holds7_6 0 1185 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_4 2691 1148) (Block.part data7_5 0 1948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2691 1148 (by decide +kernel)) (Block.ok.part holds7_5 0 1948 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_3 3534 305) (Block.part data7_4 0 2691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3534 305 (by decide +kernel)) (Block.ok.part holds7_4 0 2691 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_3 613 2921)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 613 2921 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1524 2315) (Block.part data7_3 0 613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1524 2315 (by decide +kernel)) (Block.ok.part holds7_3 0 613 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2363 1476) (Block.part data7_2 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2363 1476 (by decide +kernel)) (Block.ok.part holds7_2 0 1524 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3094 744) (Block.part data7_1 0 2363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3094 744 (by decide +kernel)) (Block.ok.part holds7_1 0 2363 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3094)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3094 (by decide +kernel))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.part data6_13 66 3902)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_13 66 3902 (by decide +kernel))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_12 427 3541) (Block.part data6_13 0 66))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 427 3541 (by decide +kernel)) (Block.ok.part holds6_13 0 66 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_11 788 3179) (Block.part data6_12 0 427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 788 3179 (by decide +kernel)) (Block.ok.part holds6_12 0 427 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_10 1322 2646) (Block.part data6_11 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1322 2646 (by decide +kernel)) (Block.ok.part holds6_11 0 788 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_9 1826 2141) (Block.part data6_10 0 1322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1826 2141 (by decide +kernel)) (Block.ok.part holds6_10 0 1322 (by decide +kernel)))
