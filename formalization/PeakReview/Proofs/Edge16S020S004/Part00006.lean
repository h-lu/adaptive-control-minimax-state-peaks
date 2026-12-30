module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S020S004.Data

/-! Terminal root 16. The kernel checks every transition on 165,639 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S004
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

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_0 2268 1004)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 2268 1004 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_0 1428 840)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1428 840 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 570 858)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 570 858 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 570)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 570 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_3 1418 1612)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 1418 1612 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_2 2638 392) (Block.part data7_3 0 1418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2638 392 (by decide +kernel)) (Block.ok.part holds7_3 0 1418 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_2 881 1757)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 881 1757 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_1 2154 876) (Block.part data7_2 0 881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2154 876 (by decide +kernel)) (Block.ok.part holds7_2 0 881 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 497 1657)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 497 1657 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 2341 688) (Block.part data7_1 0 497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2341 688 (by decide +kernel)) (Block.ok.part holds7_1 0 497 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1339 1002)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1339 1002 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1339)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1339 (by decide +kernel))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.part data6_7 1126 2780)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_7 1126 2780 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_6 2181 1725) (Block.part data6_7 0 1126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2181 1725 (by decide +kernel)) (Block.ok.part holds6_7 0 1126 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_5 3195 711) (Block.part data6_6 0 2181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3195 711 (by decide +kernel)) (Block.ok.part holds6_6 0 2181 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.part data6_5 399 2796)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 399 2796 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_4 1560 2345) (Block.part data6_5 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1560 2345 (by decide +kernel)) (Block.ok.part holds6_5 0 399 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_3 2816 1090) (Block.part data6_4 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2816 1090 (by decide +kernel)) (Block.ok.part holds6_4 0 1560 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_3 344 2472)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 344 2472 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_2 1939 1967) (Block.part data6_3 0 344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1939 1967 (by decide +kernel)) (Block.ok.part holds6_3 0 344 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_1 3781 125) (Block.part data6_2 0 1939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3781 125 (by decide +kernel)) (Block.ok.part holds6_2 0 1939 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_1 1837 1944)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 1837 1944 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 12 1825)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 12 1825 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1893 2012) (Block.part data6_1 0 12))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1893 2012 (by decide +kernel)) (Block.ok.part holds6_1 0 12 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1893)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1893 (by decide +kernel))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.part data5_12 756 3268)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_12 756 3268 (by decide +kernel))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_11 1404 2620) (Block.part data5_12 0 756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 1404 2620 (by decide +kernel)) (Block.ok.part holds5_12 0 756 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_10 2168 1856) (Block.part data5_11 0 1404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 2168 1856 (by decide +kernel)) (Block.ok.part holds5_11 0 1404 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_9 2950 1074) (Block.part data5_10 0 2168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 2950 1074 (by decide +kernel)) (Block.ok.part holds5_10 0 2168 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_8 3718 306) (Block.part data5_9 0 2950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3718 306 (by decide +kernel)) (Block.ok.part holds5_9 0 2950 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.part data5_8 438 3280)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_8 438 3280 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_7 1234 2790) (Block.part data5_8 0 438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1234 2790 (by decide +kernel)) (Block.ok.part holds5_8 0 438 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_6 1673 2351) (Block.part data5_7 0 1234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1673 2351 (by decide +kernel)) (Block.ok.part holds5_7 0 1234 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_5 2371 1653) (Block.part data5_6 0 1673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2371 1653 (by decide +kernel)) (Block.ok.part holds5_6 0 1673 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_4 3478 546) (Block.part data5_5 0 2371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3478 546 (by decide +kernel)) (Block.ok.part holds5_5 0 2371 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_4 636 2842)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 636 2842 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 1791 2233) (Block.part data5_4 0 636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1791 2233 (by decide +kernel)) (Block.ok.part holds5_4 0 636 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 3052 972) (Block.part data5_3 0 1791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3052 972 (by decide +kernel)) (Block.ok.part holds5_3 0 1791 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_2 373 2679)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 373 2679 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1628 2396) (Block.part data5_2 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1628 2396 (by decide +kernel)) (Block.ok.part holds5_2 0 373 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2901 1122) (Block.part data5_1 0 1628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2901 1122 (by decide +kernel)) (Block.ok.part holds5_1 0 1628 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2901)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2901 (by decide +kernel))
