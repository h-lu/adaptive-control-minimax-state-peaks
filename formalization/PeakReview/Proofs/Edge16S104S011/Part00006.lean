module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S011.Data

/-! Terminal root 16. The kernel checks every transition on 160,653 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S011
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
  Block.pass (b := (Block.part data16_0 602 889)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 602 889 (by decide +kernel))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 602 (by decide +kernel))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.part data15_1 856 2097)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 856 2097 (by decide +kernel))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_0 2285 668) (Block.part data15_1 0 856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_0 2285 668 (by decide +kernel)) (Block.ok.part holds15_1 0 856 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 2285)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 2285 (by decide +kernel))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_1 2808 386) data14_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 2808 386 (by decide +kernel)) holds14_2)

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 3093 101) (Block.part data14_1 0 2808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 3093 101 (by decide +kernel)) (Block.ok.part holds14_1 0 2808 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 3093)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 3093 (by decide +kernel))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.part data13_2 1746 2136)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_2 1746 2136 (by decide +kernel))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_1 3021 861) (Block.part data13_2 0 1746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 3021 861 (by decide +kernel)) (Block.ok.part holds13_2 0 1746 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_1 511 2510)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 511 2510 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 2229 1653) (Block.part data13_1 0 511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 2229 1653 (by decide +kernel)) (Block.ok.part holds13_1 0 511 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2229)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2229 (by decide +kernel))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.part data12_4 1619 2117)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_4 1619 2117 (by decide +kernel))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_3 3122 613) (Block.part data12_4 0 1619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 3122 613 (by decide +kernel)) (Block.ok.part holds12_4 0 1619 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.part data12_3 834 2288)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_3 834 2288 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_2 2410 1325) (Block.part data12_3 0 834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 2410 1325 (by decide +kernel)) (Block.ok.part holds12_3 0 834 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.part data12_2 69 2341)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 69 2341 (by decide +kernel))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_1 1306 2429) (Block.part data12_2 0 69))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 1306 2429 (by decide +kernel)) (Block.ok.part holds12_2 0 69 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2437 1298) (Block.part data12_1 0 1306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2437 1298 (by decide +kernel)) (Block.ok.part holds12_1 0 1306 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2437)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2437 (by decide +kernel))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.part data11_7 1515 2255)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_7 1515 2255 (by decide +kernel))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_6 3558 211) (Block.part data11_7 0 1515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3558 211 (by decide +kernel)) (Block.ok.part holds11_7 0 1515 (by decide +kernel)))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.part data11_6 1552 2006)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_6 1552 2006 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_5 3136 634) (Block.part data11_6 0 1552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3136 634 (by decide +kernel)) (Block.ok.part holds11_6 0 1552 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.part data11_5 911 2225)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_5 911 2225 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_4 2429 1340) (Block.part data11_5 0 911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2429 1340 (by decide +kernel)) (Block.ok.part holds11_5 0 911 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_4 174 2255)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 174 2255 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_3 1528 2242) (Block.part data11_4 0 174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 1528 2242 (by decide +kernel)) (Block.ok.part holds11_4 0 174 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_2 2733 1036) (Block.part data11_3 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2733 1036 (by decide +kernel)) (Block.ok.part holds11_3 0 1528 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_2 277 2456)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 277 2456 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 1324 2446) (Block.part data11_2 0 277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 1324 2446 (by decide +kernel)) (Block.ok.part holds11_2 0 277 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2299 1470) (Block.part data11_1 0 1324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2299 1470 (by decide +kernel)) (Block.ok.part holds11_1 0 1324 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2299)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2299 (by decide +kernel))

theorem holds9_23 : Block.ok 16 data9_23 :=
  Block.pass (b := (Block.part data10_12 1856 2149)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_12 1856 2149 (by decide +kernel))

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.add (Block.part data10_11 3828 177) (Block.part data10_12 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 3828 177 (by decide +kernel)) (Block.ok.part holds10_12 0 1856 (by decide +kernel)))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.part data10_11 2110 1718)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 2110 1718 (by decide +kernel))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.part data10_11 426 1684)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 426 1684 (by decide +kernel))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.add (Block.part data10_10 2684 1320) (Block.part data10_11 0 426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2684 1320 (by decide +kernel)) (Block.ok.part holds10_11 0 426 (by decide +kernel)))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.part data10_10 973 1711)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 973 1711 (by decide +kernel))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_9 3161 844) (Block.part data10_10 0 973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 3161 844 (by decide +kernel)) (Block.ok.part holds10_10 0 973 (by decide +kernel)))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.part data10_9 1140 2021)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 1140 2021 (by decide +kernel))
