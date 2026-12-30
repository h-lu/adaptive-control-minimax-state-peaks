module

public import PeakReview.Proofs.Press18.Part00051

/-! Terminal root 18. The kernel checks every transition on 165,959 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press18
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_11 : Block.ok 18 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_9 3087 748) (Block.part data23_10 0 2871))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 3087 748 (by decide +kernel)) (Block.ok.part holds23_10 0 2871 (by decide +kernel)))

theorem holds22_10 : Block.ok 18 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_8 3218 616) (Block.part data23_9 0 3087))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 3218 616 (by decide +kernel)) (Block.ok.part holds23_9 0 3087 (by decide +kernel)))

theorem holds22_9 : Block.ok 18 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_7 3450 384) (Block.part data23_8 0 3218))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 3450 384 (by decide +kernel)) (Block.ok.part holds23_8 0 3218 (by decide +kernel)))

theorem holds22_8 : Block.ok 18 data22_8 :=
  Block.pass (b := (Block.part data23_7 116 3334)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_7 116 3334 (by decide +kernel))

theorem holds22_7 : Block.ok 18 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 570 3264) (Block.part data23_7 0 116))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 570 3264 (by decide +kernel)) (Block.ok.part holds23_7 0 116 (by decide +kernel)))

theorem holds22_6 : Block.ok 18 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 1368 2466) (Block.part data23_6 0 570))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1368 2466 (by decide +kernel)) (Block.ok.part holds23_6 0 570 (by decide +kernel)))

theorem holds22_5 : Block.ok 18 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 1747 2088) (Block.part data23_5 0 1368))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1747 2088 (by decide +kernel)) (Block.ok.part holds23_5 0 1368 (by decide +kernel)))

theorem holds22_4 : Block.ok 18 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2230 1604) (Block.part data23_4 0 1747))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2230 1604 (by decide +kernel)) (Block.ok.part holds23_4 0 1747 (by decide +kernel)))

theorem holds22_3 : Block.ok 18 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2631 1203) (Block.part data23_3 0 2230))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2631 1203 (by decide +kernel)) (Block.ok.part holds23_3 0 2230 (by decide +kernel)))

theorem holds22_2 : Block.ok 18 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2970 864) (Block.part data23_2 0 2631))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2970 864 (by decide +kernel)) (Block.ok.part holds23_2 0 2631 (by decide +kernel)))

theorem holds22_1 : Block.ok 18 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3416 418) (Block.part data23_1 0 2970))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3416 418 (by decide +kernel)) (Block.ok.part holds23_1 0 2970 (by decide +kernel)))

theorem holds22_0 : Block.ok 18 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3416)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3416 (by decide +kernel))

theorem holds21_15 : Block.ok 18 data21_15 :=
  Block.pass (b := (Block.part data22_15 654 3274)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_15 654 3274 (by decide +kernel))

theorem holds21_14 : Block.ok 18 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_14 1196 2732) (Block.part data22_15 0 654))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1196 2732 (by decide +kernel)) (Block.ok.part holds22_15 0 654 (by decide +kernel)))

theorem holds21_13 : Block.ok 18 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_13 1463 2465) (Block.part data22_14 0 1196))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 1463 2465 (by decide +kernel)) (Block.ok.part holds22_14 0 1196 (by decide +kernel)))

theorem holds21_12 : Block.ok 18 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_12 1553 2374) (Block.part data22_13 0 1463))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1553 2374 (by decide +kernel)) (Block.ok.part holds22_13 0 1463 (by decide +kernel)))

theorem holds21_11 : Block.ok 18 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_11 1490 2438) (Block.part data22_12 0 1553))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1490 2438 (by decide +kernel)) (Block.ok.part holds22_12 0 1553 (by decide +kernel)))

theorem holds21_10 : Block.ok 18 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_10 1311 2617) (Block.part data22_11 0 1490))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1311 2617 (by decide +kernel)) (Block.ok.part holds22_11 0 1490 (by decide +kernel)))

theorem holds21_9 : Block.ok 18 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_9 1075 2853) (Block.part data22_10 0 1311))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1075 2853 (by decide +kernel)) (Block.ok.part holds22_10 0 1311 (by decide +kernel)))

theorem holds21_8 : Block.ok 18 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_8 947 2980) (Block.part data22_9 0 1075))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 947 2980 (by decide +kernel)) (Block.ok.part holds22_9 0 1075 (by decide +kernel)))

theorem holds21_7 : Block.ok 18 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_7 902 3026) (Block.part data22_8 0 947))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 902 3026 (by decide +kernel)) (Block.ok.part holds22_8 0 947 (by decide +kernel)))

theorem holds21_6 : Block.ok 18 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_6 1016 2912) (Block.part data22_7 0 902))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1016 2912 (by decide +kernel)) (Block.ok.part holds22_7 0 902 (by decide +kernel)))

theorem holds21_5 : Block.ok 18 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_5 984 2944) (Block.part data22_6 0 1016))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 984 2944 (by decide +kernel)) (Block.ok.part holds22_6 0 1016 (by decide +kernel)))

theorem holds21_4 : Block.ok 18 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_4 574 3353) (Block.part data22_5 0 984))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 574 3353 (by decide +kernel)) (Block.ok.part holds22_5 0 984 (by decide +kernel)))

theorem holds21_3 : Block.ok 18 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_3 275 3653) (Block.part data22_4 0 574))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 275 3653 (by decide +kernel)) (Block.ok.part holds22_4 0 574 (by decide +kernel)))

theorem holds21_2 : Block.ok 18 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_2 142 3786) (Block.part data22_3 0 275))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 142 3786 (by decide +kernel)) (Block.ok.part holds22_3 0 275 (by decide +kernel)))

theorem holds21_1 : Block.ok 18 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_1 98 3830) (Block.part data22_2 0 142))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 98 3830 (by decide +kernel)) (Block.ok.part holds22_2 0 142 (by decide +kernel)))

theorem holds21_0 : Block.ok 18 data21_0 :=
  Block.pass (b := (Block.add data22_0 (Block.part data22_1 0 98))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds22_0 (Block.ok.part holds22_1 0 98 (by decide +kernel)))

theorem holds20_13 : Block.ok 18 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_14 3995 25) data21_15)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 3995 25 (by decide +kernel)) holds21_15)

theorem holds20_12 : Block.ok 18 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_13 3715 306) (Block.part data21_14 0 3995))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3715 306 (by decide +kernel)) (Block.ok.part holds21_14 0 3995 (by decide +kernel)))

theorem holds20_11 : Block.ok 18 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_12 3263 757) (Block.part data21_13 0 3715))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3263 757 (by decide +kernel)) (Block.ok.part holds21_13 0 3715 (by decide +kernel)))

theorem holds20_10 : Block.ok 18 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_11 2725 1296) (Block.part data21_12 0 3263))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2725 1296 (by decide +kernel)) (Block.ok.part holds21_12 0 3263 (by decide +kernel)))

theorem holds20_9 : Block.ok 18 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_10 2435 1585) (Block.part data21_11 0 2725))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2435 1585 (by decide +kernel)) (Block.ok.part holds21_11 0 2725 (by decide +kernel)))

theorem holds20_8 : Block.ok 18 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_9 1880 2141) (Block.part data21_10 0 2435))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 1880 2141 (by decide +kernel)) (Block.ok.part holds21_10 0 2435 (by decide +kernel)))

theorem holds20_7 : Block.ok 18 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_8 1310 2710) (Block.part data21_9 0 1880))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1310 2710 (by decide +kernel)) (Block.ok.part holds21_9 0 1880 (by decide +kernel)))

theorem holds20_6 : Block.ok 18 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_7 734 3286) (Block.part data21_8 0 1310))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 734 3286 (by decide +kernel)) (Block.ok.part holds21_8 0 1310 (by decide +kernel)))

theorem holds20_5 : Block.ok 18 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_6 205 3816) (Block.part data21_7 0 734))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 205 3816 (by decide +kernel)) (Block.ok.part holds21_7 0 734 (by decide +kernel)))

theorem holds20_4 : Block.ok 18 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 3441 580) (Block.add data21_5 (Block.part data21_6 0 205)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3441 580 (by decide +kernel)) (Block.ok.add holds21_5 (Block.ok.part holds21_6 0 205 (by decide +kernel))))

theorem holds20_3 : Block.ok 18 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 2357 1663) (Block.part data21_4 0 3441))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2357 1663 (by decide +kernel)) (Block.ok.part holds21_4 0 3441 (by decide +kernel)))

theorem holds20_2 : Block.ok 18 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 1535 2486) (Block.part data21_3 0 2357))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1535 2486 (by decide +kernel)) (Block.ok.part holds21_3 0 2357 (by decide +kernel)))

theorem holds20_1 : Block.ok 18 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 956 3064) (Block.part data21_2 0 1535))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 956 3064 (by decide +kernel)) (Block.ok.part holds21_2 0 1535 (by decide +kernel)))

theorem holds20_0 : Block.ok 18 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 956))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 956 (by decide +kernel)))
