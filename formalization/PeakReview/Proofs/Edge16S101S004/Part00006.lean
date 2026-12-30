module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S004.Data

/-! Terminal root 16. The kernel checks every transition on 164,559 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S004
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

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_0 2404 982)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 2404 982 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.part data13_0 1286 1118)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 1286 1118 (by decide +kernel))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 1286)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 1286 (by decide +kernel))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.part data12_2 1833 1631)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 1833 1631 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_2 27 1806)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 27 1806 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 1910 1553) (Block.part data12_2 0 27))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 1910 1553 (by decide +kernel)) (Block.ok.part holds12_2 0 27 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_0 3317 146) (Block.part data12_1 0 1910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3317 146 (by decide +kernel)) (Block.ok.part holds12_1 0 1910 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1632 1685)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1632 1685 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1632)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1632 (by decide +kernel))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.part data11_5 1758 2184)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_5 1758 2184 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_4 3730 211) (Block.part data11_5 0 1758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3730 211 (by decide +kernel)) (Block.ok.part holds11_5 0 1758 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.part data11_4 1793 1937)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 1793 1937 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_3 3517 424) (Block.part data11_4 0 1793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3517 424 (by decide +kernel)) (Block.ok.part holds11_4 0 1793 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_3 1439 2078)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 1439 2078 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_2 3291 650) (Block.part data11_3 0 1439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3291 650 (by decide +kernel)) (Block.ok.part holds11_3 0 1439 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 779 2512)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 779 2512 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 2258 1683) (Block.part data11_2 0 779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2258 1683 (by decide +kernel)) (Block.ok.part holds11_2 0 779 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 21 2237)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 21 2237 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 1821 2120) (Block.part data11_1 0 21))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 1821 2120 (by decide +kernel)) (Block.ok.part holds11_1 0 21 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1821)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1821 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.part data10_10 1760 2101)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 1760 2101 (by decide +kernel))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_9 3403 458) (Block.part data10_10 0 1760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 3403 458 (by decide +kernel)) (Block.ok.part holds10_10 0 1760 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.part data10_9 1078 2325)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 1078 2325 (by decide +kernel))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_8 2538 1323) (Block.part data10_9 0 1078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 2538 1323 (by decide +kernel)) (Block.ok.part holds10_9 0 1078 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_8 58 2480)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 58 2480 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_7 1437 2423) (Block.part data10_8 0 58))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 1437 2423 (by decide +kernel)) (Block.ok.part holds10_8 0 58 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_6 2843 1018) (Block.part data10_7 0 1437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2843 1018 (by decide +kernel)) (Block.ok.part holds10_7 0 1437 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_6 315 2528)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 315 2528 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_5 1709 2152) (Block.part data10_6 0 315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1709 2152 (by decide +kernel)) (Block.ok.part holds10_6 0 315 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_4 2848 1013) (Block.part data10_5 0 1709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2848 1013 (by decide +kernel)) (Block.ok.part holds10_5 0 1709 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_3 3792 68) (Block.part data10_4 0 2848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3792 68 (by decide +kernel)) (Block.ok.part holds10_4 0 2848 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_3 918 2874)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 918 2874 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_2 1888 1973) (Block.part data10_3 0 918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1888 1973 (by decide +kernel)) (Block.ok.part holds10_3 0 918 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 3184 677) (Block.part data10_2 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3184 677 (by decide +kernel)) (Block.ok.part holds10_2 0 1888 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 761 2423)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 761 2423 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2288 1572) (Block.part data10_1 0 761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2288 1572 (by decide +kernel)) (Block.ok.part holds10_1 0 761 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2288)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2288 (by decide +kernel))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.part data9_16 1030 2969)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_16 1030 2969 (by decide +kernel))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_15 2017 1981) (Block.part data9_16 0 1030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2017 1981 (by decide +kernel)) (Block.ok.part holds9_16 0 1030 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_14 3011 988) (Block.part data9_15 0 2017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 3011 988 (by decide +kernel)) (Block.ok.part holds9_15 0 2017 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_13 3716 282) (Block.part data9_14 0 3011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 3716 282 (by decide +kernel)) (Block.ok.part holds9_14 0 3011 (by decide +kernel)))
