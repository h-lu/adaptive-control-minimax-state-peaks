module

public import PeakReview.Proofs.Edge16S068.Part00020

/-! Terminal root 16. The kernel checks every transition on 162,405 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S068
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_16 3393 632) (Block.add data17_17 (Block.part data17_18 0 542)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3393 632 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 542 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 2178 1847) (Block.part data17_16 0 3393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2178 1847 (by decide +kernel)) (Block.ok.part holds17_16 0 3393 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 940 3085) (Block.part data17_15 0 2178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 940 3085 (by decide +kernel)) (Block.ok.part holds17_15 0 2178 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 3829 196) (Block.add data17_13 (Block.part data17_14 0 940)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3829 196 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 940 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 2684 1341) (Block.part data17_12 0 3829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2684 1341 (by decide +kernel)) (Block.ok.part holds17_12 0 3829 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 1671 2354) (Block.part data17_11 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1671 2354 (by decide +kernel)) (Block.ok.part holds17_11 0 2684 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 751 3274) (Block.part data17_10 0 1671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 751 3274 (by decide +kernel)) (Block.ok.part holds17_10 0 1671 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 3886 139) (Block.add data17_8 (Block.part data17_9 0 751)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3886 139 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 751 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 3069 956) (Block.part data17_7 0 3886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3069 956 (by decide +kernel)) (Block.ok.part holds17_7 0 3886 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 2518 1507) (Block.part data17_6 0 3069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2518 1507 (by decide +kernel)) (Block.ok.part holds17_6 0 3069 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 2076 1949) (Block.part data17_5 0 2518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2076 1949 (by decide +kernel)) (Block.ok.part holds17_5 0 2518 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 1524 2501) (Block.part data17_4 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1524 2501 (by decide +kernel)) (Block.ok.part holds17_4 0 2076 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1008 3017) (Block.part data17_3 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1008 3017 (by decide +kernel)) (Block.ok.part holds17_3 0 1524 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 458 3567) (Block.part data17_2 0 1008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 458 3567 (by decide +kernel)) (Block.ok.part holds17_2 0 1008 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 458 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_16 2636 1292) data16_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 2636 1292 (by decide +kernel)) holds16_17)

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 1259 2668) (Block.part data16_16 0 2636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 1259 2668 (by decide +kernel)) (Block.ok.part holds16_16 0 2636 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_13 3853 75) (Block.add data16_14 (Block.part data16_15 0 1259)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 3853 75 (by decide +kernel)) (Block.ok.add holds16_14 (Block.ok.part holds16_15 0 1259 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_12 2578 1349) (Block.part data16_13 0 3853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2578 1349 (by decide +kernel)) (Block.ok.part holds16_13 0 3853 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 1417 2511) (Block.part data16_12 0 2578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1417 2511 (by decide +kernel)) (Block.ok.part holds16_12 0 2578 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 198 3729) (Block.part data16_11 0 1417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 198 3729 (by decide +kernel)) (Block.ok.part holds16_11 0 1417 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 2942 986) (Block.add data16_9 (Block.part data16_10 0 198)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2942 986 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 198 (by decide +kernel))))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 1833 2094) (Block.part data16_8 0 2942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1833 2094 (by decide +kernel)) (Block.ok.part holds16_8 0 2942 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 698 3230) (Block.part data16_7 0 1833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 698 3230 (by decide +kernel)) (Block.ok.part holds16_7 0 1833 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 3646 282) (Block.add data16_5 (Block.part data16_6 0 698)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 3646 282 (by decide +kernel)) (Block.ok.add holds16_5 (Block.ok.part holds16_6 0 698 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 2770 1158) (Block.part data16_4 0 3646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 2770 1158 (by decide +kernel)) (Block.ok.part holds16_4 0 3646 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1849 2078) (Block.part data16_3 0 2770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1849 2078 (by decide +kernel)) (Block.ok.part holds16_3 0 2770 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 891 3037) (Block.part data16_2 0 1849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 891 3037 (by decide +kernel)) (Block.ok.part holds16_2 0 1849 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 891 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 2862 953) data15_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 2862 953 (by decide +kernel)) holds15_13)

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 1830 1985) (Block.part data15_12 0 2862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 1830 1985 (by decide +kernel)) (Block.ok.part holds15_12 0 2862 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 729 3087) (Block.part data15_11 0 1830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 729 3087 (by decide +kernel)) (Block.ok.part holds15_11 0 1830 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 3409 406) (Block.add data15_9 (Block.part data15_10 0 729)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3409 406 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 729 (by decide +kernel))))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 2422 1393) (Block.part data15_8 0 3409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 2422 1393 (by decide +kernel)) (Block.ok.part holds15_8 0 3409 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 1195 2621) (Block.part data15_7 0 2422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 1195 2621 (by decide +kernel)) (Block.ok.part holds15_7 0 2422 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 62 3753) (Block.part data15_6 0 1195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 62 3753 (by decide +kernel)) (Block.ok.part holds15_6 0 1195 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 2905 911) (Block.add data15_4 (Block.part data15_5 0 62)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 2905 911 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 62 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1892 1923) (Block.part data15_3 0 2905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1892 1923 (by decide +kernel)) (Block.ok.part holds15_3 0 2905 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 923 2892) (Block.part data15_2 0 1892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 923 2892 (by decide +kernel)) (Block.ok.part holds15_2 0 1892 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 923 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_9 3594 280) data14_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 3594 280 (by decide +kernel)) holds14_10)

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_8 3286 587) (Block.part data14_9 0 3594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 3286 587 (by decide +kernel)) (Block.ok.part holds14_9 0 3594 (by decide +kernel)))
