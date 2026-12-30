module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S013.Data

/-! Terminal root 16. The kernel checks every transition on 165,325 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S013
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
  Block.pass (b := (Block.part data16_0 473 538)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 473 538 (by decide +kernel))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 473)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 473 (by decide +kernel))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.part data15_1 1459 1324)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 1459 1324 (by decide +kernel))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.part data15_1 256 1203)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 256 1203 (by decide +kernel))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_0 2005 778) (Block.part data15_1 0 256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_0 2005 778 (by decide +kernel)) (Block.ok.part holds15_1 0 256 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.part data15_0 859 1146)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 859 1146 (by decide +kernel))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 859)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 859 (by decide +kernel))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.part data14_4 353 2916)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_4 353 2916 (by decide +kernel))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_3 1206 2062) (Block.part data14_4 0 353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 1206 2062 (by decide +kernel)) (Block.ok.part holds14_4 0 353 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_2 1985 1283) (Block.part data14_3 0 1206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1985 1283 (by decide +kernel)) (Block.ok.part holds14_3 0 1206 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_1 2876 392) (Block.part data14_2 0 1985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 2876 392 (by decide +kernel)) (Block.ok.part holds14_2 0 1985 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.part data14_1 322 2554)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_1 322 2554 (by decide +kernel))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 1558 1710) (Block.part data14_1 0 322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 1558 1710 (by decide +kernel)) (Block.ok.part holds14_1 0 322 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 1558)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 1558 (by decide +kernel))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.part data13_6 193 3710)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_6 193 3710 (by decide +kernel))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_5 645 3257) (Block.part data13_6 0 193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 645 3257 (by decide +kernel)) (Block.ok.part holds13_6 0 193 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_4 1465 2437) (Block.part data13_5 0 645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 1465 2437 (by decide +kernel)) (Block.ok.part holds13_5 0 645 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_3 2012 1890) (Block.part data13_4 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2012 1890 (by decide +kernel)) (Block.ok.part holds13_4 0 1465 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_2 2937 965) (Block.part data13_3 0 2012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2937 965 (by decide +kernel)) (Block.ok.part holds13_3 0 2012 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.part data13_2 14 2923)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_2 14 2923 (by decide +kernel))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_1 1064 2838) (Block.part data13_2 0 14))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1064 2838 (by decide +kernel)) (Block.ok.part holds13_2 0 14 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 2338 1564) (Block.part data13_1 0 1064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 2338 1564 (by decide +kernel)) (Block.ok.part holds13_1 0 1064 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2338)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2338 (by decide +kernel))

theorem holds11_12 : Block.ok 16 data11_12 :=
  Block.pass (b := (Block.part data12_8 828 3006)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_8 828 3006 (by decide +kernel))

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_7 1542 2292) (Block.part data12_8 0 828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1542 2292 (by decide +kernel)) (Block.ok.part holds12_8 0 828 (by decide +kernel)))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_6 2546 1288) (Block.part data12_7 0 1542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 2546 1288 (by decide +kernel)) (Block.ok.part holds12_7 0 1542 (by decide +kernel)))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_5 3687 147) (Block.part data12_6 0 2546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 3687 147 (by decide +kernel)) (Block.ok.part holds12_6 0 2546 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.part data12_5 647 3040)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_5 647 3040 (by decide +kernel))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_4 1816 2018) (Block.part data12_5 0 647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1816 2018 (by decide +kernel)) (Block.ok.part holds12_5 0 647 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_3 2753 1081) (Block.part data12_4 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2753 1081 (by decide +kernel)) (Block.ok.part holds12_4 0 1816 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.part data12_3 119 2634)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_3 119 2634 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_2 1462 2372) (Block.part data12_3 0 119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1462 2372 (by decide +kernel)) (Block.ok.part holds12_3 0 119 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 2752 1082) (Block.part data12_2 0 1462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2752 1082 (by decide +kernel)) (Block.ok.part holds12_2 0 1462 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 388 2364)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 388 2364 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2143 1690) (Block.part data12_1 0 388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2143 1690 (by decide +kernel)) (Block.ok.part holds12_1 0 388 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2143)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2143 (by decide +kernel))

theorem holds10_16 : Block.ok 16 data10_16 :=
  Block.pass (b := (Block.part data11_12 244 3785)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_12 244 3785 (by decide +kernel))

theorem holds10_15 : Block.ok 16 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_11 742 3287) (Block.part data11_12 0 244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 742 3287 (by decide +kernel)) (Block.ok.part holds11_12 0 244 (by decide +kernel)))

theorem holds10_14 : Block.ok 16 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_10 1171 2858) (Block.part data11_11 0 742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 1171 2858 (by decide +kernel)) (Block.ok.part holds11_11 0 742 (by decide +kernel)))

theorem holds10_13 : Block.ok 16 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_9 1997 2032) (Block.part data11_10 0 1171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 1997 2032 (by decide +kernel)) (Block.ok.part holds11_10 0 1171 (by decide +kernel)))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_8 2694 1335) (Block.part data11_9 0 1997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 2694 1335 (by decide +kernel)) (Block.ok.part holds11_9 0 1997 (by decide +kernel)))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_7 3227 802) (Block.part data11_8 0 2694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3227 802 (by decide +kernel)) (Block.ok.part holds11_8 0 2694 (by decide +kernel)))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.part data11_7 47 3180)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_7 47 3180 (by decide +kernel))
