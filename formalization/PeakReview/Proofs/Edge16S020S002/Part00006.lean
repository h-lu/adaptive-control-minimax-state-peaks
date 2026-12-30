module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S020S002.Data

/-! Terminal root 16. The kernel checks every transition on 159,264 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 232 925)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 232 925 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 232)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 232 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_1 1702 1286)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 1702 1286 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_1 478 1224)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 478 1224 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_0 2605 383) (Block.part data6_1 0 478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2605 383 (by decide +kernel)) (Block.ok.part holds6_1 0 478 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_0 1639 966)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1639 966 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 850 789)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 850 789 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 850)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 850 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.part data5_5 1816 1822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 1816 1822 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_4 3418 219) (Block.part data5_5 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3418 219 (by decide +kernel)) (Block.ok.part holds5_5 0 1816 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_4 1317 2101)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 1317 2101 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_3 3071 567) (Block.part data5_4 0 1317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3071 567 (by decide +kernel)) (Block.ok.part holds5_4 0 1317 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_3 1120 1951)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 1120 1951 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_2 2790 847) (Block.part data5_3 0 1120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2790 847 (by decide +kernel)) (Block.ok.part holds5_3 0 1120 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_2 851 1939)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 851 1939 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 2456 1182) (Block.part data5_2 0 851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2456 1182 (by decide +kernel)) (Block.ok.part holds5_2 0 851 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 434 2022)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 434 2022 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 1979 1658) (Block.part data5_1 0 434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 1979 1658 (by decide +kernel)) (Block.ok.part holds5_1 0 434 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1979)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1979 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_10 690 3050)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_10 690 3050 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_9 1372 2367) (Block.part data4_10 0 690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1372 2367 (by decide +kernel)) (Block.ok.part holds4_10 0 690 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_8 2115 1624) (Block.part data4_9 0 1372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2115 1624 (by decide +kernel)) (Block.ok.part holds4_9 0 1372 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_7 2911 829) (Block.part data4_8 0 2115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2911 829 (by decide +kernel)) (Block.ok.part holds4_8 0 2115 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.part data4_7 3 2908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 3 2908 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 755 2984) (Block.part data4_7 0 3))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 755 2984 (by decide +kernel)) (Block.ok.part holds4_7 0 3 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 1590 2149) (Block.part data4_6 0 755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1590 2149 (by decide +kernel)) (Block.ok.part holds4_6 0 755 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 2342 1397) (Block.part data4_5 0 1590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2342 1397 (by decide +kernel)) (Block.ok.part holds4_5 0 1590 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 3203 537) (Block.part data4_4 0 2342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3203 537 (by decide +kernel)) (Block.ok.part holds4_4 0 2342 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_3 417 2786)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 417 2786 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1376 2363) (Block.part data4_3 0 417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1376 2363 (by decide +kernel)) (Block.ok.part holds4_3 0 417 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2186 1553) (Block.part data4_2 0 1376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2186 1553 (by decide +kernel)) (Block.ok.part holds4_2 0 1376 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2961 778) (Block.part data4_1 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2961 778 (by decide +kernel)) (Block.ok.part holds4_1 0 2186 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2961)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2961 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_12 3176 606) data3_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 3176 606 (by decide +kernel)) holds3_13)

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 2638 1145) (Block.part data3_12 0 3176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 2638 1145 (by decide +kernel)) (Block.ok.part holds3_12 0 3176 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 2256 1526) (Block.part data3_11 0 2638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2256 1526 (by decide +kernel)) (Block.ok.part holds3_11 0 2638 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 1933 1850) (Block.part data3_10 0 2256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 1933 1850 (by decide +kernel)) (Block.ok.part holds3_10 0 2256 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 1750 2032) (Block.part data3_9 0 1933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1750 2032 (by decide +kernel)) (Block.ok.part holds3_9 0 1933 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 1581 2202) (Block.part data3_8 0 1750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1581 2202 (by decide +kernel)) (Block.ok.part holds3_8 0 1750 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 1315 2467) (Block.part data3_7 0 1581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1315 2467 (by decide +kernel)) (Block.ok.part holds3_7 0 1581 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 1171 2612) (Block.part data3_6 0 1315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1171 2612 (by decide +kernel)) (Block.ok.part holds3_6 0 1315 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1003 2779) (Block.part data3_5 0 1171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1003 2779 (by decide +kernel)) (Block.ok.part holds3_5 0 1171 (by decide +kernel)))
