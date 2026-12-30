module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S013.Data

/-! Terminal root 16. The kernel checks every transition on 163,755 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S013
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

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.part data13_0 1612 613)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 1612 613 (by decide +kernel))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 1612)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 1612 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_1 2343 1092)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 2343 1092 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.part data12_1 893 1450)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 893 1450 (by decide +kernel))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_0 3174 261) (Block.part data12_1 0 893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3174 261 (by decide +kernel)) (Block.ok.part holds12_1 0 893 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1907 1267)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1907 1267 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1907)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1907 (by decide +kernel))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.part data11_4 2833 1042)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 2833 1042 (by decide +kernel))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.part data11_4 1780 1053)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 1780 1053 (by decide +kernel))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.part data11_4 396 1384)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 396 1384 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_3 2567 1308) (Block.part data11_4 0 396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2567 1308 (by decide +kernel)) (Block.ok.part holds11_4 0 396 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.part data11_3 846 1721)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 846 1721 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_2 3203 672) (Block.part data11_3 0 846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3203 672 (by decide +kernel)) (Block.ok.part holds11_3 0 846 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_2 1831 1372)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 1831 1372 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_2 385 1446)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 385 1446 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_1 2846 1029) (Block.part data11_2 0 385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2846 1029 (by decide +kernel)) (Block.ok.part holds11_2 0 385 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_1 1286 1560)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1286 1560 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_0 3623 251) (Block.part data11_1 0 1286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3623 251 (by decide +kernel)) (Block.ok.part holds11_1 0 1286 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1927 1696)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1927 1696 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1927)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1927 (by decide +kernel))

theorem holds9_27 : Block.ok 16 data9_27 :=
  Block.pass (b := (Block.part data10_12 2419 1521)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_12 2419 1521 (by decide +kernel))

theorem holds9_26 : Block.ok 16 data9_26 :=
  Block.pass (b := (Block.part data10_12 851 1568)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_12 851 1568 (by decide +kernel))

theorem holds9_25 : Block.ok 16 data9_25 :=
  Block.pass (b := (Block.add (Block.part data10_11 3231 708) (Block.part data10_12 0 851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 3231 708 (by decide +kernel)) (Block.ok.part holds10_12 0 851 (by decide +kernel)))

theorem holds9_24 : Block.ok 16 data9_24 :=
  Block.pass (b := (Block.part data10_11 1633 1598)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 1633 1598 (by decide +kernel))

theorem holds9_23 : Block.ok 16 data9_23 :=
  Block.pass (b := (Block.add (Block.part data10_10 3919 20) (Block.part data10_11 0 1633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 3919 20 (by decide +kernel)) (Block.ok.part holds10_11 0 1633 (by decide +kernel)))

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.part data10_10 2286 1633)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 2286 1633 (by decide +kernel))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.part data10_10 686 1600)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 686 1600 (by decide +kernel))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.add (Block.part data10_9 2858 1081) (Block.part data10_10 0 686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 2858 1081 (by decide +kernel)) (Block.ok.part holds10_10 0 686 (by decide +kernel)))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.part data10_9 960 1898)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 960 1898 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_8 2991 948) (Block.part data10_9 0 960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 2991 948 (by decide +kernel)) (Block.ok.part holds10_9 0 960 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_8 1183 1808)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 1183 1808 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_7 3191 748) (Block.part data10_8 0 1183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3191 748 (by decide +kernel)) (Block.ok.part holds10_8 0 1183 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.part data10_7 1288 1903)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 1288 1903 (by decide +kernel))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_6 3339 601) (Block.part data10_7 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3339 601 (by decide +kernel)) (Block.ok.part holds10_7 0 1288 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.part data10_6 1537 1802)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 1537 1802 (by decide +kernel))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_5 3594 345) (Block.part data10_6 0 1537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3594 345 (by decide +kernel)) (Block.ok.part holds10_6 0 1537 (by decide +kernel)))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.part data10_5 1689 1905)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 1689 1905 (by decide +kernel))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_4 3640 299) (Block.part data10_5 0 1689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3640 299 (by decide +kernel)) (Block.ok.part holds10_5 0 1689 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_4 1636 2004)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 1636 2004 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_3 3636 303) (Block.part data10_4 0 1636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3636 303 (by decide +kernel)) (Block.ok.part holds10_4 0 1636 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_3 1514 2122)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 1514 2122 (by decide +kernel))
