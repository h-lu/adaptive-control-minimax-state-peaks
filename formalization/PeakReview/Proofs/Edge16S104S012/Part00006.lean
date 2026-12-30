module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S012.Data

/-! Terminal root 16. The kernel checks every transition on 163,612 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S012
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
  Block.pass (b := (Block.part data16_0 1035 718)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 1035 718 (by decide +kernel))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 1035)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 1035 (by decide +kernel))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.part data15_1 501 1738)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 501 1738 (by decide +kernel))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_0 1232 1007) (Block.part data15_1 0 501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_0 1232 1007 (by decide +kernel)) (Block.ok.part holds15_1 0 501 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 1232)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 1232 (by decide +kernel))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_1 2638 346) data14_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 2638 346 (by decide +kernel)) holds14_2)

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 2455 529) (Block.part data14_1 0 2638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 2455 529 (by decide +kernel)) (Block.ok.part holds14_1 0 2638 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 2455)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 2455 (by decide +kernel))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.part data13_2 1376 2439)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_2 1376 2439 (by decide +kernel))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_1 2513 1301) (Block.part data13_2 0 1376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 2513 1301 (by decide +kernel)) (Block.ok.part holds13_2 0 1376 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_0 3813 1) (Block.part data13_1 0 2513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 3813 1 (by decide +kernel)) (Block.ok.part holds13_1 0 2513 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.part data13_0 1821 1992)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 1821 1992 (by decide +kernel))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 1821)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 1821 (by decide +kernel))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.part data12_4 739 2880)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_4 739 2880 (by decide +kernel))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_3 1216 2403) (Block.part data12_4 0 739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 1216 2403 (by decide +kernel)) (Block.ok.part holds12_4 0 739 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_2 1803 1815) (Block.part data12_3 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1803 1815 (by decide +kernel)) (Block.ok.part holds12_3 0 1216 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 3089 530) (Block.part data12_2 0 1803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 3089 530 (by decide +kernel)) (Block.ok.part holds12_2 0 1803 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 707 2382)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 707 2382 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 1881 1737) (Block.part data12_1 0 707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 1881 1737 (by decide +kernel)) (Block.ok.part holds12_1 0 707 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1881)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1881 (by decide +kernel))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.part data11_6 1724 2145)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_6 1724 2145 (by decide +kernel))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_5 3185 684) (Block.part data11_6 0 1724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3185 684 (by decide +kernel)) (Block.ok.part holds11_6 0 1724 (by decide +kernel)))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.part data11_5 359 2826)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_5 359 2826 (by decide +kernel))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_4 1408 2461) (Block.part data11_5 0 359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 1408 2461 (by decide +kernel)) (Block.ok.part holds11_5 0 359 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_3 3076 793) (Block.part data11_4 0 1408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3076 793 (by decide +kernel)) (Block.ok.part holds11_4 0 1408 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_3 1030 2046)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 1030 2046 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_2 2876 993) (Block.part data11_3 0 1030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2876 993 (by decide +kernel)) (Block.ok.part holds11_3 0 1030 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 722 2154)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 722 2154 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 2254 1615) (Block.part data11_2 0 722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2254 1615 (by decide +kernel)) (Block.ok.part holds11_2 0 722 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 82 2172)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 82 2172 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 1708 2161) (Block.part data11_1 0 82))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 1708 2161 (by decide +kernel)) (Block.ok.part holds11_1 0 82 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1708)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1708 (by decide +kernel))

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.part data10_11 2549 1450)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 2549 1450 (by decide +kernel))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.part data10_11 894 1655)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 894 1655 (by decide +kernel))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.add (Block.part data10_10 2893 1105) (Block.part data10_11 0 894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2893 1105 (by decide +kernel)) (Block.ok.part holds10_11 0 894 (by decide +kernel)))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.part data10_10 863 2030)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 863 2030 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_9 2607 1391) (Block.part data10_10 0 863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 2607 1391 (by decide +kernel)) (Block.ok.part holds10_10 0 863 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_9 136 2471)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 136 2471 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_8 1677 2321) (Block.part data10_9 0 136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 1677 2321 (by decide +kernel)) (Block.ok.part holds10_9 0 136 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_7 3338 660) (Block.part data10_8 0 1677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3338 660 (by decide +kernel)) (Block.ok.part holds10_8 0 1677 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.part data10_7 1139 2199)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 1139 2199 (by decide +kernel))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_6 3149 849) (Block.part data10_7 0 1139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3149 849 (by decide +kernel)) (Block.ok.part holds10_7 0 1139 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_6 1119 2030)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 1119 2030 (by decide +kernel))
