module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S102S000.Data

/-! Terminal root 16. The kernel checks every transition on 143,137 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_0 1472 1010)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1472 1010 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_0 908 564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 908 564 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 425 483)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 425 483 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 425)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 425 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_3 1772 1475)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 1772 1475 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_3 390 1382)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 390 1382 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 2255 992) (Block.part data3_3 0 390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2255 992 (by decide +kernel)) (Block.ok.part holds3_3 0 390 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 591 1664)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 591 1664 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 2159 1088) (Block.part data3_2 0 591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2159 1088 (by decide +kernel)) (Block.ok.part holds3_2 0 591 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 330 1829)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 330 1829 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 1805 1442) (Block.part data3_1 0 330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 1805 1442 (by decide +kernel)) (Block.ok.part holds3_1 0 330 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1805)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1805 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.part data2_7 1613 2313)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_7 1613 2313 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_6 3706 220) (Block.part data2_7 0 1613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3706 220 (by decide +kernel)) (Block.ok.part holds2_7 0 1613 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.part data2_6 1421 2285)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_6 1421 2285 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_5 3273 653) (Block.part data2_6 0 1421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3273 653 (by decide +kernel)) (Block.ok.part holds2_6 0 1421 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_5 1082 2191)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_5 1082 2191 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 2324 1601) (Block.part data2_5 0 1082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2324 1601 (by decide +kernel)) (Block.ok.part holds2_5 0 1082 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_3 3435 491) (Block.part data2_4 0 2324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3435 491 (by decide +kernel)) (Block.ok.part holds2_4 0 2324 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_3 570 2865)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 570 2865 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 1528 2398) (Block.part data2_3 0 570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1528 2398 (by decide +kernel)) (Block.ok.part holds2_3 0 570 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2404 1522) (Block.part data2_2 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2404 1522 (by decide +kernel)) (Block.ok.part holds2_2 0 1528 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3232 693) (Block.part data2_1 0 2404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3232 693 (by decide +kernel)) (Block.ok.part holds2_1 0 2404 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3232)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3232 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_11 770 2942)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_11 770 2942 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 1793 1918) (Block.part data1_11 0 770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 1793 1918 (by decide +kernel)) (Block.ok.part holds1_11 0 770 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 2848 863) (Block.part data1_10 0 1793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2848 863 (by decide +kernel)) (Block.ok.part holds1_10 0 1793 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 3511 200) (Block.part data1_9 0 2848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 3511 200 (by decide +kernel)) (Block.ok.part holds1_9 0 2848 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.part data1_8 422 3089)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_8 422 3089 (by decide +kernel))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 1145 2567) (Block.part data1_8 0 422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1145 2567 (by decide +kernel)) (Block.ok.part holds1_8 0 422 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 1426 2285) (Block.part data1_7 0 1145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1426 2285 (by decide +kernel)) (Block.ok.part holds1_7 0 1145 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 1288 2423) (Block.part data1_6 0 1426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1288 2423 (by decide +kernel)) (Block.ok.part holds1_6 0 1426 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 1215 2496) (Block.part data1_5 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1215 2496 (by decide +kernel)) (Block.ok.part holds1_5 0 1288 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 983 2729) (Block.part data1_4 0 1215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 983 2729 (by decide +kernel)) (Block.ok.part holds1_4 0 1215 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 590 3121) (Block.part data1_3 0 983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 590 3121 (by decide +kernel)) (Block.ok.part holds1_3 0 983 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 222 3489) (Block.part data1_2 0 590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 222 3489 (by decide +kernel)) (Block.ok.part holds1_2 0 590 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 222 (by decide +kernel)))
