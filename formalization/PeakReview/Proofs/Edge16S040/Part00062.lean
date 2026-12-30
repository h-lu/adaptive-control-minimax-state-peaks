module

public import PeakReview.Proofs.Edge16S040.Part00055

/-! Terminal root 16. The kernel checks every transition on 167,668 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S040
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 2268 1679) (Block.part data18_11 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2268 1679 (by decide +kernel)) (Block.ok.part holds18_11 0 2995 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 1615 2333) (Block.part data18_10 0 2268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 1615 2333 (by decide +kernel)) (Block.ok.part holds18_10 0 2268 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 974 2974) (Block.part data18_9 0 1615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 974 2974 (by decide +kernel)) (Block.ok.part holds18_9 0 1615 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 270 3677) (Block.part data18_8 0 974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 270 3677 (by decide +kernel)) (Block.ok.part holds18_8 0 974 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 3378 570) (Block.add data18_6 (Block.part data18_7 0 270)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3378 570 (by decide +kernel)) (Block.ok.add holds18_6 (Block.ok.part holds18_7 0 270 (by decide +kernel))))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 2743 1205) (Block.part data18_5 0 3378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2743 1205 (by decide +kernel)) (Block.ok.part holds18_5 0 3378 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2153 1794) (Block.part data18_4 0 2743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2153 1794 (by decide +kernel)) (Block.ok.part holds18_4 0 2743 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1471 2477) (Block.part data18_3 0 2153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1471 2477 (by decide +kernel)) (Block.ok.part holds18_3 0 2153 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 665 3283) (Block.part data18_2 0 1471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 665 3283 (by decide +kernel)) (Block.ok.part holds18_2 0 1471 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 665 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_35 2966 963) data17_36)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 2966 963 (by decide +kernel)) holds17_36)

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_34 2050 1879) (Block.part data17_35 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 2050 1879 (by decide +kernel)) (Block.ok.part holds17_35 0 2966 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_33 1192 2737) (Block.part data17_34 0 2050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 1192 2737 (by decide +kernel)) (Block.ok.part holds17_34 0 2050 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_32 325 3604) (Block.part data17_33 0 1192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 325 3604 (by decide +kernel)) (Block.ok.part holds17_33 0 1192 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_30 3349 580) (Block.add data17_31 (Block.part data17_32 0 325)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3349 580 (by decide +kernel)) (Block.ok.add holds17_31 (Block.ok.part holds17_32 0 325 (by decide +kernel))))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_29 2463 1466) (Block.part data17_30 0 3349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 2463 1466 (by decide +kernel)) (Block.ok.part holds17_30 0 3349 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 1497 2432) (Block.part data17_29 0 2463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 1497 2432 (by decide +kernel)) (Block.ok.part holds17_29 0 2463 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 486 3443) (Block.part data17_28 0 1497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 486 3443 (by decide +kernel)) (Block.ok.part holds17_28 0 1497 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_25 3347 582) (Block.add data17_26 (Block.part data17_27 0 486)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 3347 582 (by decide +kernel)) (Block.ok.add holds17_26 (Block.ok.part holds17_27 0 486 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_24 2178 1751) (Block.part data17_25 0 3347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2178 1751 (by decide +kernel)) (Block.ok.part holds17_25 0 3347 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 1117 2812) (Block.part data17_24 0 2178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 1117 2812 (by decide +kernel)) (Block.ok.part holds17_24 0 2178 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 3905 24) (Block.add data17_22 (Block.part data17_23 0 1117)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 3905 24 (by decide +kernel)) (Block.ok.add holds17_22 (Block.ok.part holds17_23 0 1117 (by decide +kernel))))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 2738 1191) (Block.part data17_21 0 3905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 2738 1191 (by decide +kernel)) (Block.ok.part holds17_21 0 3905 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 1647 2282) (Block.part data17_20 0 2738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1647 2282 (by decide +kernel)) (Block.ok.part holds17_20 0 2738 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 522 3406) (Block.part data17_19 0 1647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 522 3406 (by decide +kernel)) (Block.ok.part holds17_19 0 1647 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 3232 697) (Block.add data17_17 (Block.part data17_18 0 522)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3232 697 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 522 (by decide +kernel))))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 1990 1939) (Block.part data17_16 0 3232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1990 1939 (by decide +kernel)) (Block.ok.part holds17_16 0 3232 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 709 3220) (Block.part data17_15 0 1990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 709 3220 (by decide +kernel)) (Block.ok.part holds17_15 0 1990 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 3379 550) (Block.add data17_13 (Block.part data17_14 0 709)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3379 550 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 709 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 2228 1701) (Block.part data17_12 0 3379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2228 1701 (by decide +kernel)) (Block.ok.part holds17_12 0 3379 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 1030 2899) (Block.part data17_11 0 2228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1030 2899 (by decide +kernel)) (Block.ok.part holds17_11 0 2228 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 3809 120) (Block.add data17_9 (Block.part data17_10 0 1030)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3809 120 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 1030 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 2744 1185) (Block.part data17_8 0 3809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2744 1185 (by decide +kernel)) (Block.ok.part holds17_8 0 3809 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 1697 2232) (Block.part data17_7 0 2744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1697 2232 (by decide +kernel)) (Block.ok.part holds17_7 0 2744 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 580 3349) (Block.part data17_6 0 1697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 580 3349 (by decide +kernel)) (Block.ok.part holds17_6 0 1697 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3427 502) (Block.add data17_4 (Block.part data17_5 0 580)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3427 502 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 580 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2340 1589) (Block.part data17_3 0 3427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2340 1589 (by decide +kernel)) (Block.ok.part holds17_3 0 3427 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1252 2677) (Block.part data17_2 0 2340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1252 2677 (by decide +kernel)) (Block.ok.part holds17_2 0 2340 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1252 (by decide +kernel)))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_27 2889 1128) data16_28)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 2889 1128 (by decide +kernel)) holds16_28)

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_26 1858 2159) (Block.part data16_27 0 2889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 1858 2159 (by decide +kernel)) (Block.ok.part holds16_27 0 2889 (by decide +kernel)))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_25 819 3198) (Block.part data16_26 0 1858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 819 3198 (by decide +kernel)) (Block.ok.part holds16_26 0 1858 (by decide +kernel)))
