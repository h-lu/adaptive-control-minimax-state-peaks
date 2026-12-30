module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S011.Data

/-! Terminal root 16. The kernel checks every transition on 162,838 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S011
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

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.part data16_0 1227 1342)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 1227 1342 (by decide +kernel))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 1227)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 1227 (by decide +kernel))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.part data15_1 1083 981)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 1083 981 (by decide +kernel))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_0 1518 545) (Block.part data15_1 0 1083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_0 1518 545 (by decide +kernel)) (Block.ok.part holds15_1 0 1083 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 1518)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 1518 (by decide +kernel))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.part data14_2 781 1925)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_2 781 1925 (by decide +kernel))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 721 1984) (Block.part data14_2 0 781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 721 1984 (by decide +kernel)) (Block.ok.part holds14_2 0 781 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 721 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.part data13_2 1794 1986)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_2 1794 1986 (by decide +kernel))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_1 3603 176) (Block.part data13_2 0 1794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 3603 176 (by decide +kernel)) (Block.ok.part holds13_2 0 1794 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_1 1547 2056)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 1547 2056 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 2534 1245) (Block.part data13_1 0 1547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 2534 1245 (by decide +kernel)) (Block.ok.part holds13_1 0 1547 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2534)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2534 (by decide +kernel))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.part data12_4 1201 2450)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_4 1201 2450 (by decide +kernel))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_3 2612 1038) (Block.part data12_4 0 1201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2612 1038 (by decide +kernel)) (Block.ok.part holds12_4 0 1201 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_3 749 1863)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_3 749 1863 (by decide +kernel))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_2 2105 1546) (Block.part data12_3 0 749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 2105 1546 (by decide +kernel)) (Block.ok.part holds12_3 0 749 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_1 2778 872) (Block.part data12_2 0 2105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2778 872 (by decide +kernel)) (Block.ok.part holds12_2 0 2105 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 3143 507) (Block.part data12_1 0 2778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3143 507 (by decide +kernel)) (Block.ok.part holds12_1 0 2778 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 3143)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 3143 (by decide +kernel))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.part data11_6 1779 2007)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_6 1779 2007 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_5 3034 752) (Block.part data11_6 0 1779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3034 752 (by decide +kernel)) (Block.ok.part holds11_6 0 1779 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.part data11_5 612 2422)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_5 612 2422 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_4 2120 1666) (Block.part data11_5 0 612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2120 1666 (by decide +kernel)) (Block.ok.part holds11_5 0 612 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_4 300 1820)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 300 1820 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_3 2082 1703) (Block.part data11_4 0 300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2082 1703 (by decide +kernel)) (Block.ok.part holds11_4 0 300 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_2 3681 105) (Block.part data11_3 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3681 105 (by decide +kernel)) (Block.ok.part holds11_3 0 2082 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_2 1162 2519)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 1162 2519 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 2102 1684) (Block.part data11_2 0 1162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2102 1684 (by decide +kernel)) (Block.ok.part holds11_2 0 1162 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2898 887) (Block.part data11_1 0 2102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2898 887 (by decide +kernel)) (Block.ok.part holds11_1 0 2102 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2898)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2898 (by decide +kernel))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.part data10_10 2200 1741)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 2200 1741 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.part data10_10 472 1728)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 472 1728 (by decide +kernel))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_9 2624 1316) (Block.part data10_10 0 472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 2624 1316 (by decide +kernel)) (Block.ok.part holds10_10 0 472 (by decide +kernel)))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.part data10_9 765 1859)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 765 1859 (by decide +kernel))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_8 2539 1402) (Block.part data10_9 0 765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 2539 1402 (by decide +kernel)) (Block.ok.part holds10_9 0 765 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.part data10_8 546 1993)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 546 1993 (by decide +kernel))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_7 2544 1396) (Block.part data10_8 0 546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 2544 1396 (by decide +kernel)) (Block.ok.part holds10_8 0 546 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_7 655 1889)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 655 1889 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_6 2660 1281) (Block.part data10_7 0 655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2660 1281 (by decide +kernel)) (Block.ok.part holds10_7 0 655 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_6 884 1776)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 884 1776 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_5 2788 1152) (Block.part data10_6 0 884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2788 1152 (by decide +kernel)) (Block.ok.part holds10_6 0 884 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_5 637 2151)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 637 2151 (by decide +kernel))
