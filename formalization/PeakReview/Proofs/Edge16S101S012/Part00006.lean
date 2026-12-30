module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S012.Data

/-! Terminal root 16. The kernel checks every transition on 163,806 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := data17_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds17_0

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.part data14_0 1336 1071)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 1336 1071 (by decide +kernel))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 1336)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 1336 (by decide +kernel))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_1 806 2016)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 806 2016 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 1451 1370) (Block.part data13_1 0 806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 1451 1370 (by decide +kernel)) (Block.ok.part holds13_1 0 806 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 1451)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 1451 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_2 1006 2399)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 1006 2399 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 2659 745) (Block.part data12_2 0 1006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2659 745 (by decide +kernel)) (Block.ok.part holds12_2 0 1006 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 485 2174)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 485 2174 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2248 1156) (Block.part data12_1 0 485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2248 1156 (by decide +kernel)) (Block.ok.part holds12_1 0 485 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2248)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2248 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.part data11_4 1514 2445)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 1514 2445 (by decide +kernel))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_3 3036 923) (Block.part data11_4 0 1514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3036 923 (by decide +kernel)) (Block.ok.part holds11_4 0 1514 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.part data11_3 1002 2034)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 1002 2034 (by decide +kernel))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_2 3770 188) (Block.part data11_3 0 1002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3770 188 (by decide +kernel)) (Block.ok.part holds11_3 0 1002 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_2 1544 2226)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 1544 2226 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_1 3275 684) (Block.part data11_2 0 1544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3275 684 (by decide +kernel)) (Block.ok.part holds11_2 0 1544 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_1 1366 1909)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1366 1909 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_0 3812 146) (Block.part data11_1 0 1366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3812 146 (by decide +kernel)) (Block.ok.part holds11_1 0 1366 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1967 1845)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1967 1845 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1967)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1967 (by decide +kernel))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_9 1539 2270)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 1539 2270 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_8 3031 778) (Block.part data10_9 0 1539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3031 778 (by decide +kernel)) (Block.ok.part holds10_9 0 1539 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.part data10_8 616 2415)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 616 2415 (by decide +kernel))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_7 2103 1706) (Block.part data10_8 0 616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 2103 1706 (by decide +kernel)) (Block.ok.part holds10_8 0 616 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.part data10_7 65 2038)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 65 2038 (by decide +kernel))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_6 2077 1731) (Block.part data10_7 0 65))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2077 1731 (by decide +kernel)) (Block.ok.part holds10_7 0 65 (by decide +kernel)))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.part data10_6 555 1522)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 555 1522 (by decide +kernel))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_5 2506 1303) (Block.part data10_6 0 555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2506 1303 (by decide +kernel)) (Block.ok.part holds10_6 0 555 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_5 207 2299)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 207 2299 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_4 1804 2005) (Block.part data10_5 0 207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 1804 2005 (by decide +kernel)) (Block.ok.part holds10_5 0 207 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_3 3398 410) (Block.part data10_4 0 1804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3398 410 (by decide +kernel)) (Block.ok.part holds10_4 0 1804 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 1124 2274)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 1124 2274 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 2747 1062) (Block.part data10_3 0 1124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2747 1062 (by decide +kernel)) (Block.ok.part holds10_3 0 1124 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_2 724 2023)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 724 2023 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 2487 1322) (Block.part data10_2 0 724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2487 1322 (by decide +kernel)) (Block.ok.part holds10_2 0 724 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 284 2203)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 284 2203 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 1996 1812) (Block.part data10_1 0 284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 1996 1812 (by decide +kernel)) (Block.ok.part holds10_1 0 284 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1996)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1996 (by decide +kernel))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.part data9_17 1157 2804)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_17 1157 2804 (by decide +kernel))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_16 2422 1538) (Block.part data9_17 0 1157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 2422 1538 (by decide +kernel)) (Block.ok.part holds9_17 0 1157 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_15 3671 289) (Block.part data9_16 0 2422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 3671 289 (by decide +kernel)) (Block.ok.part holds9_16 0 2422 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.part data9_15 863 2808)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_15 863 2808 (by decide +kernel))
