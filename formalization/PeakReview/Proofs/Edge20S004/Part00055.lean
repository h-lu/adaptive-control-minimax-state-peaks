module

public import PeakReview.Proofs.Edge20S004.Part00048

/-! Terminal root 20. The kernel checks every transition on 165,461 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 2924 1060) (Block.part data14_10 0 3504))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2924 1060 (by decide +kernel)) (Block.ok.part holds14_10 0 3504 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 2166 1819) (Block.part data14_9 0 2924))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 2166 1819 (by decide +kernel)) (Block.ok.part holds14_9 0 2924 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 1293 2691) (Block.part data14_8 0 2166))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 1293 2691 (by decide +kernel)) (Block.ok.part holds14_8 0 2166 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 383 3602) (Block.part data14_7 0 1293))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 383 3602 (by decide +kernel)) (Block.ok.part holds14_7 0 1293 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3526 459) (Block.add data14_5 (Block.part data14_6 0 383)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3526 459 (by decide +kernel)) (Block.ok.add holds14_5 (Block.ok.part holds14_6 0 383 (by decide +kernel))))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2659 1325) (Block.part data14_4 0 3526))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2659 1325 (by decide +kernel)) (Block.ok.part holds14_4 0 3526 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1732 2253) (Block.part data14_3 0 2659))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1732 2253 (by decide +kernel)) (Block.ok.part holds14_3 0 2659 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 915 3069) (Block.part data14_2 0 1732))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 915 3069 (by decide +kernel)) (Block.ok.part holds14_2 0 1732 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 915))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 915 (by decide +kernel)))

theorem holds12_17 : Block.ok 20 data12_17 :=
  Block.pass (b := (Block.add (Block.part data13_18 3312 685) data13_19)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_18 3312 685 (by decide +kernel)) holds13_19)

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_17 2777 1221) (Block.part data13_18 0 3312))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 2777 1221 (by decide +kernel)) (Block.ok.part holds13_18 0 3312 (by decide +kernel)))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_16 2234 1763) (Block.part data13_17 0 2777))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 2234 1763 (by decide +kernel)) (Block.ok.part holds13_17 0 2777 (by decide +kernel)))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_15 1983 2014) (Block.part data13_16 0 2234))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 1983 2014 (by decide +kernel)) (Block.ok.part holds13_16 0 2234 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_14 1650 2348) (Block.part data13_15 0 1983))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 1650 2348 (by decide +kernel)) (Block.ok.part holds13_15 0 1983 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_13 1265 2732) (Block.part data13_14 0 1650))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 1265 2732 (by decide +kernel)) (Block.ok.part holds13_14 0 1650 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_12 880 3117) (Block.part data13_13 0 1265))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 880 3117 (by decide +kernel)) (Block.ok.part holds13_13 0 1265 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_11 537 3461) (Block.part data13_12 0 880))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 537 3461 (by decide +kernel)) (Block.ok.part holds13_12 0 880 (by decide +kernel)))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 249 3748) (Block.part data13_11 0 537))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 249 3748 (by decide +kernel)) (Block.ok.part holds13_11 0 537 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_8 3865 133) (Block.add data13_9 (Block.part data13_10 0 249)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3865 133 (by decide +kernel)) (Block.ok.add holds13_9 (Block.ok.part holds13_10 0 249 (by decide +kernel))))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 3515 482) (Block.part data13_8 0 3865))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 3515 482 (by decide +kernel)) (Block.ok.part holds13_8 0 3865 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 3066 931) (Block.part data13_7 0 3515))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 3066 931 (by decide +kernel)) (Block.ok.part holds13_7 0 3515 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 2592 1406) (Block.part data13_6 0 3066))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 2592 1406 (by decide +kernel)) (Block.ok.part holds13_6 0 3066 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2003 1994) (Block.part data13_5 0 2592))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2003 1994 (by decide +kernel)) (Block.ok.part holds13_5 0 2592 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1550 2447) (Block.part data13_4 0 2003))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1550 2447 (by decide +kernel)) (Block.ok.part holds13_4 0 2003 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1073 2925) (Block.part data13_3 0 1550))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1073 2925 (by decide +kernel)) (Block.ok.part holds13_3 0 1550 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 604 3393) (Block.part data13_2 0 1073))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 604 3393 (by decide +kernel)) (Block.ok.part holds13_2 0 1073 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 604))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 604 (by decide +kernel)))

theorem holds11_16 : Block.ok 20 data11_16 :=
  Block.pass (b := (Block.add (Block.part data12_16 3576 345) data12_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_16 3576 345 (by decide +kernel)) holds12_17)

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_15 3176 745) (Block.part data12_16 0 3576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 3176 745 (by decide +kernel)) (Block.ok.part holds12_16 0 3576 (by decide +kernel)))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_14 2843 1078) (Block.part data12_15 0 3176))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 2843 1078 (by decide +kernel)) (Block.ok.part holds12_15 0 3176 (by decide +kernel)))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_13 2586 1335) (Block.part data12_14 0 2843))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 2586 1335 (by decide +kernel)) (Block.ok.part holds12_14 0 2843 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_12 2394 1527) (Block.part data12_13 0 2586))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 2394 1527 (by decide +kernel)) (Block.ok.part holds12_13 0 2586 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_11 2208 1714) (Block.part data12_12 0 2394))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 2208 1714 (by decide +kernel)) (Block.ok.part holds12_12 0 2394 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 1951 1970) (Block.part data12_11 0 2208))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 1951 1970 (by decide +kernel)) (Block.ok.part holds12_11 0 2208 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 1771 2150) (Block.part data12_10 0 1951))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 1771 2150 (by decide +kernel)) (Block.ok.part holds12_10 0 1951 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 1753 2168) (Block.part data12_9 0 1771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1753 2168 (by decide +kernel)) (Block.ok.part holds12_9 0 1771 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 1689 2232) (Block.part data12_8 0 1753))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1689 2232 (by decide +kernel)) (Block.ok.part holds12_8 0 1753 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1487 2434) (Block.part data12_7 0 1689))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1487 2434 (by decide +kernel)) (Block.ok.part holds12_7 0 1689 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 1242 2680) (Block.part data12_6 0 1487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1242 2680 (by decide +kernel)) (Block.ok.part holds12_6 0 1487 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 926 2995) (Block.part data12_5 0 1242))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 926 2995 (by decide +kernel)) (Block.ok.part holds12_5 0 1242 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 645 3276) (Block.part data12_4 0 926))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 645 3276 (by decide +kernel)) (Block.ok.part holds12_4 0 926 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 390 3531) (Block.part data12_3 0 645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 390 3531 (by decide +kernel)) (Block.ok.part holds12_3 0 645 (by decide +kernel)))
