module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S080S000.Data

/-! Terminal root 16. The kernel checks every transition on 96,929 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_0 2926 951)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 2926 951 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_0 2150 776)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 2150 776 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 1298 852)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1298 852 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 552 746)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 552 746 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 552)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 552 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_4 896 2629)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_4 896 2629 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_3 1819 1705) (Block.part data2_4 0 896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1819 1705 (by decide +kernel)) (Block.ok.part holds2_4 0 896 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_2 2811 714) (Block.part data2_3 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2811 714 (by decide +kernel)) (Block.ok.part holds2_3 0 1819 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_2 444 2367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 444 2367 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_1 1845 1679) (Block.part data2_2 0 444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1845 1679 (by decide +kernel)) (Block.ok.part holds2_2 0 444 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_1 23 1822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 23 1822 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 1850 1674) (Block.part data2_1 0 23))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 1850 1674 (by decide +kernel)) (Block.ok.part holds2_1 0 23 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1850)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1850 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_7 249 3760)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 249 3760 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_6 660 3348) (Block.part data1_7 0 249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 660 3348 (by decide +kernel)) (Block.ok.part holds1_7 0 249 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_5 1079 2930) (Block.part data1_6 0 660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1079 2930 (by decide +kernel)) (Block.ok.part holds1_6 0 660 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_4 1762 2246) (Block.part data1_5 0 1079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1762 2246 (by decide +kernel)) (Block.ok.part holds1_5 0 1079 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_3 2753 1256) (Block.part data1_4 0 1762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2753 1256 (by decide +kernel)) (Block.ok.part holds1_4 0 1762 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_2 3994 14) (Block.part data1_3 0 2753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3994 14 (by decide +kernel)) (Block.ok.part holds1_3 0 2753 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_2 1569 2425)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_2 1569 2425 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_1 3273 736) (Block.part data1_2 0 1569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3273 736 (by decide +kernel)) (Block.ok.part holds1_2 0 1569 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.part data1_1 896 2377)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 896 2377 (by decide +kernel))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2659 1349) (Block.part data1_1 0 896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2659 1349 (by decide +kernel)) (Block.ok.part holds1_1 0 896 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2659)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2659 (by decide +kernel))
