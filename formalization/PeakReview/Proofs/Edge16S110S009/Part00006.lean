module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S009.Data

/-! Terminal root 16. The kernel checks every transition on 162,828 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S009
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
  Block.pass (b := (Block.part data16_0 798 530)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 798 530 (by decide +kernel))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 798 (by decide +kernel))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.part data15_1 656 2003)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 656 2003 (by decide +kernel))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_0 1684 975) (Block.part data15_1 0 656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_0 1684 975 (by decide +kernel)) (Block.ok.part holds15_1 0 656 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 1684)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 1684 (by decide +kernel))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.part data14_2 495 2896)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_2 495 2896 (by decide +kernel))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_1 1065 2325) (Block.part data14_2 0 495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1065 2325 (by decide +kernel)) (Block.ok.part holds14_2 0 495 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 2380 1010) (Block.part data14_1 0 1065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 2380 1010 (by decide +kernel)) (Block.ok.part holds14_1 0 1065 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 2380)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 2380 (by decide +kernel))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.part data13_3 962 2571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_3 962 2571 (by decide +kernel))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_2 2013 1520) (Block.part data13_3 0 962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2013 1520 (by decide +kernel)) (Block.ok.part holds13_3 0 962 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_1 2921 612) (Block.part data13_2 0 2013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 2921 612 (by decide +kernel)) (Block.ok.part holds13_2 0 2013 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_1 657 2264)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 657 2264 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 2515 1017) (Block.part data13_1 0 657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 2515 1017 (by decide +kernel)) (Block.ok.part holds13_1 0 657 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2515)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2515 (by decide +kernel))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.part data12_5 1700 2280)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_5 1700 2280 (by decide +kernel))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_4 3160 819) (Block.part data12_5 0 1700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 3160 819 (by decide +kernel)) (Block.ok.part holds12_5 0 1700 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.part data12_4 1030 2130)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_4 1030 2130 (by decide +kernel))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_3 2876 1103) (Block.part data12_4 0 1030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2876 1103 (by decide +kernel)) (Block.ok.part holds12_4 0 1030 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.part data12_3 410 2466)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_3 410 2466 (by decide +kernel))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_2 2124 1855) (Block.part data12_3 0 410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 2124 1855 (by decide +kernel)) (Block.ok.part holds12_3 0 410 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_1 3863 116) (Block.part data12_2 0 2124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 3863 116 (by decide +kernel)) (Block.ok.part holds12_2 0 2124 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.part data12_1 1825 2038)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 1825 2038 (by decide +kernel))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 28 1797)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 28 1797 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2206 1773) (Block.part data12_1 0 28))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2206 1773 (by decide +kernel)) (Block.ok.part holds12_1 0 28 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2206)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2206 (by decide +kernel))

theorem holds10_16 : Block.ok 16 data10_16 :=
  Block.pass (b := (Block.part data11_10 1355 2423)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_10 1355 2423 (by decide +kernel))

theorem holds10_15 : Block.ok 16 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_9 2365 1413) (Block.part data11_10 0 1355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 2365 1413 (by decide +kernel)) (Block.ok.part holds11_10 0 1355 (by decide +kernel)))

theorem holds10_14 : Block.ok 16 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_8 3395 383) (Block.part data11_9 0 2365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3395 383 (by decide +kernel)) (Block.ok.part holds11_9 0 2365 (by decide +kernel)))

theorem holds10_13 : Block.ok 16 data10_13 :=
  Block.pass (b := (Block.part data11_8 745 2650)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_8 745 2650 (by decide +kernel))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_7 2101 1677) (Block.part data11_8 0 745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 2101 1677 (by decide +kernel)) (Block.ok.part holds11_8 0 745 (by decide +kernel)))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_6 3068 710) (Block.part data11_7 0 2101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3068 710 (by decide +kernel)) (Block.ok.part holds11_7 0 2101 (by decide +kernel)))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.part data11_6 229 2839)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_6 229 2839 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_5 1121 2657) (Block.part data11_6 0 229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 1121 2657 (by decide +kernel)) (Block.ok.part holds11_6 0 229 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_4 2503 1275) (Block.part data11_5 0 1121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2503 1275 (by decide +kernel)) (Block.ok.part holds11_5 0 1121 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_3 3635 143) (Block.part data11_4 0 2503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3635 143 (by decide +kernel)) (Block.ok.part holds11_4 0 2503 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_3 1221 2414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 1221 2414 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_2 2645 1133) (Block.part data11_3 0 1221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2645 1133 (by decide +kernel)) (Block.ok.part holds11_3 0 1221 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 358 2287)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 358 2287 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 2314 1464) (Block.part data11_2 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2314 1464 (by decide +kernel)) (Block.ok.part holds11_2 0 358 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 490 1824)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 490 1824 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2154 1623) (Block.part data11_1 0 490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2154 1623 (by decide +kernel)) (Block.ok.part holds11_1 0 490 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2154)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2154 (by decide +kernel))
