module

public import PeakReview.Proofs.Edge16S109.Part00027

/-! Terminal root 16. The kernel checks every transition on 158,015 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S109
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_16 209 3776) (Block.part data17_17 0 1632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 209 3776 (by decide +kernel)) (Block.ok.part holds17_17 0 1632 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 2727 1259) (Block.add data17_15 (Block.part data17_16 0 209)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2727 1259 (by decide +kernel)) (Block.ok.add holds17_15 (Block.ok.part holds17_16 0 209 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 1298 2687) (Block.part data17_14 0 2727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1298 2687 (by decide +kernel)) (Block.ok.part holds17_14 0 2727 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 3792 194) (Block.add data17_12 (Block.part data17_13 0 1298)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3792 194 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 1298 (by decide +kernel))))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 2189 1796) (Block.part data17_11 0 3792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2189 1796 (by decide +kernel)) (Block.ok.part holds17_11 0 3792 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 528 3457) (Block.part data17_10 0 2189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 528 3457 (by decide +kernel)) (Block.ok.part holds17_10 0 2189 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 3108 877) (Block.add data17_8 (Block.part data17_9 0 528)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3108 877 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 528 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 1667 2318) (Block.part data17_7 0 3108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1667 2318 (by decide +kernel)) (Block.ok.part holds17_7 0 3108 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 405 3581) (Block.part data17_6 0 1667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 405 3581 (by decide +kernel)) (Block.ok.part holds17_6 0 1667 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3140 845) (Block.add data17_4 (Block.part data17_5 0 405)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3140 845 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 405 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2048 1938) (Block.part data17_3 0 3140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2048 1938 (by decide +kernel)) (Block.ok.part holds17_3 0 3140 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 902 3083) (Block.part data17_2 0 2048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 902 3083 (by decide +kernel)) (Block.ok.part holds17_2 0 2048 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 902 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 2951 933) data16_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2951 933 (by decide +kernel)) holds16_14)

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 1730 2155) (Block.part data16_13 0 2951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1730 2155 (by decide +kernel)) (Block.ok.part holds16_13 0 2951 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 455 3429) (Block.part data16_12 0 1730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 455 3429 (by decide +kernel)) (Block.ok.part holds16_12 0 1730 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 2807 1078) (Block.add data16_10 (Block.part data16_11 0 455)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 2807 1078 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 455 (by decide +kernel))))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 1272 2612) (Block.part data16_9 0 2807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1272 2612 (by decide +kernel)) (Block.ok.part holds16_9 0 2807 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 3647 237) (Block.add data16_7 (Block.part data16_8 0 1272)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3647 237 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 1272 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 2096 1788) (Block.part data16_6 0 3647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2096 1788 (by decide +kernel)) (Block.ok.part holds16_6 0 3647 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 573 3312) (Block.part data16_5 0 2096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 573 3312 (by decide +kernel)) (Block.ok.part holds16_5 0 2096 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3003 882) (Block.add data16_3 (Block.part data16_4 0 573)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3003 882 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 573 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1430 2454) (Block.part data16_2 0 3003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1430 2454 (by decide +kernel)) (Block.ok.part holds16_2 0 3003 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1430 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 3321 557) data15_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 3321 557 (by decide +kernel)) holds15_10)

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 2718 1160) (Block.part data15_9 0 3321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2718 1160 (by decide +kernel)) (Block.ok.part holds15_9 0 3321 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 2066 1812) (Block.part data15_8 0 2718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 2066 1812 (by decide +kernel)) (Block.ok.part holds15_8 0 2718 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 1231 2647) (Block.part data15_7 0 2066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 1231 2647 (by decide +kernel)) (Block.ok.part holds15_7 0 2066 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 271 3607) (Block.part data15_6 0 1231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 271 3607 (by decide +kernel)) (Block.ok.part holds15_6 0 1231 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3063 815) (Block.add data15_4 (Block.part data15_5 0 271)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3063 815 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 271 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2044 1834) (Block.part data15_3 0 3063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2044 1834 (by decide +kernel)) (Block.ok.part holds15_3 0 3063 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 978 2900) (Block.part data15_2 0 2044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 978 2900 (by decide +kernel)) (Block.ok.part holds15_2 0 2044 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 978 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_7 3473 153) data14_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 3473 153 (by decide +kernel)) holds14_8)

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_6 3195 431) (Block.part data14_7 0 3473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 3195 431 (by decide +kernel)) (Block.ok.part holds14_7 0 3473 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 2753 874) (Block.part data14_6 0 3195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 2753 874 (by decide +kernel)) (Block.ok.part holds14_6 0 3195 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 2229 1397) (Block.part data14_5 0 2753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 2229 1397 (by decide +kernel)) (Block.ok.part holds14_5 0 2753 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 1747 1879) (Block.part data14_4 0 2229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 1747 1879 (by decide +kernel)) (Block.ok.part holds14_4 0 2229 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1089 2538) (Block.part data14_3 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1089 2538 (by decide +kernel)) (Block.ok.part holds14_3 0 1747 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 458 3168) (Block.part data14_2 0 1089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 458 3168 (by decide +kernel)) (Block.ok.part holds14_2 0 1089 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 458 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 3077 482) data13_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 3077 482 (by decide +kernel)) holds13_7)
