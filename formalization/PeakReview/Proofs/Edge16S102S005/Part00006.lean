module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S102S005.Data

/-! Terminal root 16. The kernel checks every transition on 161,355 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S005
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

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 845 927)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 845 927 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 845)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 845 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 1252 1133)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1252 1133 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 2348 37) (Block.part data5_1 0 1252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2348 37 (by decide +kernel)) (Block.ok.part holds5_1 0 1252 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1212 1136)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1212 1136 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1212)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1212 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_3 1843 1693)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 1843 1693 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_3 21 1822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 21 1822 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_2 1678 1857) (Block.part data4_3 0 21))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1678 1857 (by decide +kernel)) (Block.ok.part holds4_3 0 21 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 3361 174) (Block.part data4_2 0 1678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3361 174 (by decide +kernel)) (Block.ok.part holds4_2 0 1678 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1715 1646)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1715 1646 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 4 1711)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 4 1711 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 1747 1788) (Block.part data4_1 0 4))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 1747 1788 (by decide +kernel)) (Block.ok.part holds4_1 0 4 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1747)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1747 (by decide +kernel))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.part data3_7 2040 1989)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 2040 1989 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_6 3851 178) (Block.part data3_7 0 2040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3851 178 (by decide +kernel)) (Block.ok.part holds3_7 0 2040 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.part data3_6 1711 2140)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 1711 2140 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_5 3532 497) (Block.part data3_6 0 1711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3532 497 (by decide +kernel)) (Block.ok.part holds3_6 0 1711 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.part data3_5 1345 2187)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 1345 2187 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_4 3052 977) (Block.part data3_5 0 1345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3052 977 (by decide +kernel)) (Block.ok.part holds3_5 0 1345 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_4 708 2344)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 708 2344 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_3 2356 1673) (Block.part data3_4 0 708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2356 1673 (by decide +kernel)) (Block.ok.part holds3_4 0 708 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 4024 5) (Block.part data3_3 0 2356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 4024 5 (by decide +kernel)) (Block.ok.part holds3_3 0 2356 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 1808 2216)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 1808 2216 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 3446 583) (Block.part data3_2 0 1808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3446 583 (by decide +kernel)) (Block.ok.part holds3_2 0 1808 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 967 2479)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 967 2479 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2519 1509) (Block.part data3_1 0 967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2519 1509 (by decide +kernel)) (Block.ok.part holds3_1 0 967 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2519)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2519 (by decide +kernel))

theorem holds1_15 : Block.ok 16 data1_15 :=
  Block.pass (b := (Block.part data2_13 432 3323)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_13 432 3323 (by decide +kernel))

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_12 992 2763) (Block.part data2_13 0 432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 992 2763 (by decide +kernel)) (Block.ok.part holds2_13 0 432 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_11 1600 2155) (Block.part data2_12 0 992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 1600 2155 (by decide +kernel)) (Block.ok.part holds2_12 0 992 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_10 1914 1841) (Block.part data2_11 0 1600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 1914 1841 (by decide +kernel)) (Block.ok.part holds2_11 0 1600 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_9 2218 1537) (Block.part data2_10 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 2218 1537 (by decide +kernel)) (Block.ok.part holds2_10 0 1914 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_8 2678 1077) (Block.part data2_9 0 2218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 2678 1077 (by decide +kernel)) (Block.ok.part holds2_9 0 2218 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_7 3191 564) (Block.part data2_8 0 2678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3191 564 (by decide +kernel)) (Block.ok.part holds2_8 0 2678 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 3663 92) (Block.part data2_7 0 3191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3663 92 (by decide +kernel)) (Block.ok.part holds2_7 0 3191 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_6 388 3275)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_6 388 3275 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 872 2883) (Block.part data2_6 0 388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 872 2883 (by decide +kernel)) (Block.ok.part holds2_6 0 388 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1188 2567) (Block.part data2_5 0 872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1188 2567 (by decide +kernel)) (Block.ok.part holds2_5 0 872 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1770 1985) (Block.part data2_4 0 1188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1770 1985 (by decide +kernel)) (Block.ok.part holds2_4 0 1188 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2305 1450) (Block.part data2_3 0 1770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2305 1450 (by decide +kernel)) (Block.ok.part holds2_3 0 1770 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2755 1000) (Block.part data2_2 0 2305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2755 1000 (by decide +kernel)) (Block.ok.part holds2_2 0 2305 (by decide +kernel)))
