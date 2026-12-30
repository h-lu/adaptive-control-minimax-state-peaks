module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107S004.Data

/-! Terminal root 16. The kernel checks every transition on 162,028 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1173 1348)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1173 1348 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1173)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1173 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_1 1982 972)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1982 972 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 955 1027)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 955 1027 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 2479 474) (Block.part data10_1 0 955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2479 474 (by decide +kernel)) (Block.ok.part holds10_1 0 955 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1345 1134)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1345 1134 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1345)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1345 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_4 2062 1295)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 2062 1295 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_4 695 1367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 695 1367 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_3 2544 813) (Block.part data9_4 0 695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2544 813 (by decide +kernel)) (Block.ok.part holds9_4 0 695 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_3 937 1607)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 937 1607 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_2 2708 649) (Block.part data9_3 0 937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2708 649 (by decide +kernel)) (Block.ok.part holds9_3 0 937 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_2 1120 1588)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 1120 1588 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_1 2990 367) (Block.part data9_2 0 1120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2990 367 (by decide +kernel)) (Block.ok.part holds9_2 0 1120 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_1 1522 1468)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1522 1468 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 105 1417)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 105 1417 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 1718 1639) (Block.part data9_1 0 105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 1718 1639 (by decide +kernel)) (Block.ok.part holds9_1 0 105 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1718)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1718 (by decide +kernel))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.part data8_10 1679 2278)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_10 1679 2278 (by decide +kernel))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_9 3307 649) (Block.part data8_10 0 1679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 3307 649 (by decide +kernel)) (Block.ok.part holds8_10 0 1679 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.part data8_9 804 2503)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_9 804 2503 (by decide +kernel))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_8 2121 1835) (Block.part data8_9 0 804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2121 1835 (by decide +kernel)) (Block.ok.part holds8_9 0 804 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_7 3537 420) (Block.part data8_8 0 2121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3537 420 (by decide +kernel)) (Block.ok.part holds8_8 0 2121 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.part data8_7 1146 2391)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_7 1146 2391 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_6 2648 1308) (Block.part data8_7 0 1146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2648 1308 (by decide +kernel)) (Block.ok.part holds8_7 0 1146 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.part data8_6 165 2483)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 165 2483 (by decide +kernel))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_5 1618 2338) (Block.part data8_6 0 165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1618 2338 (by decide +kernel)) (Block.ok.part holds8_6 0 165 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_4 3139 817) (Block.part data8_5 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 3139 817 (by decide +kernel)) (Block.ok.part holds8_5 0 1618 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_4 862 2277)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 862 2277 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_3 2575 1382) (Block.part data8_4 0 862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2575 1382 (by decide +kernel)) (Block.ok.part holds8_4 0 862 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_3 212 2363)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 212 2363 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 1656 2300) (Block.part data8_3 0 212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1656 2300 (by decide +kernel)) (Block.ok.part holds8_3 0 212 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 3055 901) (Block.part data8_2 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3055 901 (by decide +kernel)) (Block.ok.part holds8_2 0 1656 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 720 2335)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 720 2335 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2266 1690) (Block.part data8_1 0 720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2266 1690 (by decide +kernel)) (Block.ok.part holds8_1 0 720 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2266)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2266 (by decide +kernel))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.part data7_17 635 3189)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_17 635 3189 (by decide +kernel))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_16 1240 2583) (Block.part data7_17 0 635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1240 2583 (by decide +kernel)) (Block.ok.part holds7_17 0 635 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_15 1825 1998) (Block.part data7_16 0 1240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 1825 1998 (by decide +kernel)) (Block.ok.part holds7_16 0 1240 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_14 2238 1585) (Block.part data7_15 0 1825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2238 1585 (by decide +kernel)) (Block.ok.part holds7_15 0 1825 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_13 2537 1287) (Block.part data7_14 0 2238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2537 1287 (by decide +kernel)) (Block.ok.part holds7_14 0 2238 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_12 2783 1040) (Block.part data7_13 0 2537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 2783 1040 (by decide +kernel)) (Block.ok.part holds7_13 0 2537 (by decide +kernel)))
