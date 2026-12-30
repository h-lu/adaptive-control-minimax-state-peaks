module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S001.Data

/-! Terminal root 16. The kernel checks every transition on 163,139 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 870 830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 870 830 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 870)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 870 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 726 1697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 726 1697 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 1596 826) (Block.part data11_1 0 726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 1596 826 (by decide +kernel)) (Block.ok.part holds11_1 0 726 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1596)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1596 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_2 1914 1906)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1914 1906 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 3555 265) (Block.part data10_2 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3555 265 (by decide +kernel)) (Block.ok.part holds10_2 0 1914 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1453 2102)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1453 2102 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3516 303) (Block.part data10_1 0 1453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3516 303 (by decide +kernel)) (Block.ok.part holds10_1 0 1453 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1747 1769)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1747 1769 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1747)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1747 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_5 1659 2111)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 1659 2111 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 2931 839) (Block.part data9_5 0 1659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2931 839 (by decide +kernel)) (Block.ok.part holds9_5 0 1659 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_4 289 2642)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 289 2642 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 1071 2699) (Block.part data9_4 0 289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1071 2699 (by decide +kernel)) (Block.ok.part holds9_4 0 289 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 2064 1706) (Block.part data9_3 0 1071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2064 1706 (by decide +kernel)) (Block.ok.part holds9_3 0 1071 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 3546 224) (Block.part data9_2 0 2064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3546 224 (by decide +kernel)) (Block.ok.part holds9_2 0 2064 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 1140 2406)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1140 2406 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2233 1536) (Block.part data9_1 0 1140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2233 1536 (by decide +kernel)) (Block.ok.part holds9_1 0 1140 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2233)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2233 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.part data8_8 1489 2417)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 1489 2417 (by decide +kernel))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_7 2678 1228) (Block.part data8_8 0 1489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2678 1228 (by decide +kernel)) (Block.ok.part holds8_8 0 1489 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_6 3686 219) (Block.part data8_7 0 2678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3686 219 (by decide +kernel)) (Block.ok.part holds8_7 0 2678 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_6 888 2798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 888 2798 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_5 1909 1997) (Block.part data8_6 0 888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1909 1997 (by decide +kernel)) (Block.ok.part holds8_6 0 888 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 2847 1058) (Block.part data8_5 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2847 1058 (by decide +kernel)) (Block.ok.part holds8_5 0 1909 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_4 83 2764)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 83 2764 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 1232 2674) (Block.part data8_4 0 83))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 1232 2674 (by decide +kernel)) (Block.ok.part holds8_4 0 83 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2122 1783) (Block.part data8_3 0 1232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2122 1783 (by decide +kernel)) (Block.ok.part holds8_3 0 1232 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2598 1308) (Block.part data8_2 0 2122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2598 1308 (by decide +kernel)) (Block.ok.part holds8_2 0 2122 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3065 840) (Block.part data8_1 0 2598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3065 840 (by decide +kernel)) (Block.ok.part holds8_1 0 2598 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3065)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3065 (by decide +kernel))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.part data7_11 1059 2944)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_11 1059 2944 (by decide +kernel))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_10 2150 1853) (Block.part data7_11 0 1059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2150 1853 (by decide +kernel)) (Block.ok.part holds7_11 0 1059 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_9 3032 970) (Block.part data7_10 0 2150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3032 970 (by decide +kernel)) (Block.ok.part holds7_10 0 2150 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_8 3998 5) (Block.part data7_9 0 3032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3998 5 (by decide +kernel)) (Block.ok.part holds7_9 0 3032 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_8 1065 2933)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_8 1065 2933 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_7 2307 1696) (Block.part data7_8 0 1065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2307 1696 (by decide +kernel)) (Block.ok.part holds7_8 0 1065 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_6 3546 456) (Block.part data7_7 0 2307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3546 456 (by decide +kernel)) (Block.ok.part holds7_7 0 2307 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.part data7_6 607 2939)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 607 2939 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 1655 2348) (Block.part data7_6 0 607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 1655 2348 (by decide +kernel)) (Block.ok.part holds7_6 0 607 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_4 2592 1411) (Block.part data7_5 0 1655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2592 1411 (by decide +kernel)) (Block.ok.part holds7_5 0 1655 (by decide +kernel)))
