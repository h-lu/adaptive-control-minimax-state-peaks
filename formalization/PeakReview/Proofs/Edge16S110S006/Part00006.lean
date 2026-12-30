module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S006.Data

/-! Terminal root 16. The kernel checks every transition on 164,367 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_0 1144 717)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1144 717 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 580 564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 580 564 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 580)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 580 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_2 1509 1210)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 1509 1210 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 113 1396)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 113 1396 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 1444 1275) (Block.part data11_2 0 113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 1444 1275 (by decide +kernel)) (Block.ok.part holds11_2 0 113 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_0 2665 54) (Block.part data11_1 0 1444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2665 54 (by decide +kernel)) (Block.ok.part holds11_1 0 1444 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1247 1418)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1247 1418 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1247)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1247 (by decide +kernel))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_5 1699 1809)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 1699 1809 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_4 3262 246) (Block.part data10_5 0 1699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3262 246 (by decide +kernel)) (Block.ok.part holds10_5 0 1699 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_4 1263 1999)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 1263 1999 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_3 3007 501) (Block.part data10_4 0 1263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3007 501 (by decide +kernel)) (Block.ok.part holds10_4 0 1263 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 1026 1981)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 1026 1981 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 2499 1009) (Block.part data10_3 0 1026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2499 1009 (by decide +kernel)) (Block.ok.part holds10_3 0 1026 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_2 517 1982)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 517 1982 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 2156 1352) (Block.part data10_2 0 517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2156 1352 (by decide +kernel)) (Block.ok.part holds10_2 0 517 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 248 1908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 248 1908 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 1908 1600) (Block.part data10_1 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 1908 1600 (by decide +kernel)) (Block.ok.part holds10_1 0 248 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1908 (by decide +kernel))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.part data9_10 1474 2487)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 1474 2487 (by decide +kernel))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_9 3001 959) (Block.part data9_10 0 1474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3001 959 (by decide +kernel)) (Block.ok.part holds9_10 0 1474 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.part data9_9 423 2578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 423 2578 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_8 2165 1795) (Block.part data9_9 0 423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 2165 1795 (by decide +kernel)) (Block.ok.part holds9_9 0 423 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_8 38 2127)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 38 2127 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_7 1934 2026) (Block.part data9_8 0 38))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1934 2026 (by decide +kernel)) (Block.ok.part holds9_8 0 38 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_6 3735 225) (Block.part data9_7 0 1934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3735 225 (by decide +kernel)) (Block.ok.part holds9_7 0 1934 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_6 1431 2304)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 1431 2304 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_5 2801 1160) (Block.part data9_6 0 1431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2801 1160 (by decide +kernel)) (Block.ok.part holds9_6 0 1431 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_5 243 2558)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 243 2558 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 1695 2265) (Block.part data9_5 0 243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1695 2265 (by decide +kernel)) (Block.ok.part holds9_5 0 243 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_3 3127 833) (Block.part data9_4 0 1695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3127 833 (by decide +kernel)) (Block.ok.part holds9_4 0 1695 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_3 737 2390)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 737 2390 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 2410 1550) (Block.part data9_3 0 737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2410 1550 (by decide +kernel)) (Block.ok.part holds9_3 0 737 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 138 2272)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 138 2272 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1590 2370) (Block.part data9_2 0 138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1590 2370 (by decide +kernel)) (Block.ok.part holds9_2 0 138 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2899 1061) (Block.part data9_1 0 1590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2899 1061 (by decide +kernel)) (Block.ok.part holds9_1 0 1590 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2899)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2899 (by decide +kernel))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.part data8_17 840 3037)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_17 840 3037 (by decide +kernel))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_16 1685 2192) (Block.part data8_17 0 840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 1685 2192 (by decide +kernel)) (Block.ok.part holds8_17 0 840 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_15 2632 1245) (Block.part data8_16 0 1685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2632 1245 (by decide +kernel)) (Block.ok.part holds8_16 0 1685 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_14 3598 279) (Block.part data8_15 0 2632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 3598 279 (by decide +kernel)) (Block.ok.part holds8_15 0 2632 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.part data8_14 800 2798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_14 800 2798 (by decide +kernel))
