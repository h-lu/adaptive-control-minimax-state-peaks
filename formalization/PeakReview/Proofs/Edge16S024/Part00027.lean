module

public import PeakReview.Proofs.Edge16S024.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,153 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S024
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 3821 172) (Block.part data23_6 0 2980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 3821 172 (by decide +kernel)) (Block.ok.part holds23_6 0 2980 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.part data23_5 558 3263)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_5 558 3263 (by decide +kernel))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 1288 2705) (Block.part data23_5 0 558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1288 2705 (by decide +kernel)) (Block.ok.part holds23_5 0 558 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 1940 2053) (Block.part data23_4 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1940 2053 (by decide +kernel)) (Block.ok.part holds23_4 0 1288 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2411 1582) (Block.part data23_3 0 1940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2411 1582 (by decide +kernel)) (Block.ok.part holds23_3 0 1940 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2904 1089) (Block.part data23_2 0 2411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2904 1089 (by decide +kernel)) (Block.ok.part holds23_2 0 2411 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3388 604) (Block.part data23_1 0 2904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3388 604 (by decide +kernel)) (Block.ok.part holds23_1 0 2904 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3388)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3388 (by decide +kernel))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.part data22_31 42 3880)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_31 42 3880 (by decide +kernel))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_30 268 3653) (Block.part data22_31 0 42))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 268 3653 (by decide +kernel)) (Block.ok.part holds22_31 0 42 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_29 541 3380) (Block.part data22_30 0 268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 541 3380 (by decide +kernel)) (Block.ok.part holds22_30 0 268 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_28 833 3088) (Block.part data22_29 0 541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 833 3088 (by decide +kernel)) (Block.ok.part holds22_29 0 541 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_27 1114 2807) (Block.part data22_28 0 833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 1114 2807 (by decide +kernel)) (Block.ok.part holds22_28 0 833 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_26 1460 2462) (Block.part data22_27 0 1114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1460 2462 (by decide +kernel)) (Block.ok.part holds22_27 0 1114 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_25 1753 2168) (Block.part data22_26 0 1460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 1753 2168 (by decide +kernel)) (Block.ok.part holds22_26 0 1460 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_24 2186 1735) (Block.part data22_25 0 1753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 2186 1735 (by decide +kernel)) (Block.ok.part holds22_25 0 1753 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_23 2599 1322) (Block.part data22_24 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 2599 1322 (by decide +kernel)) (Block.ok.part holds22_24 0 2186 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_22 2960 961) (Block.part data22_23 0 2599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 2960 961 (by decide +kernel)) (Block.ok.part holds22_23 0 2599 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_21 3342 580) (Block.part data22_22 0 2960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 3342 580 (by decide +kernel)) (Block.ok.part holds22_22 0 2960 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_20 3727 194) (Block.part data22_21 0 3342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3727 194 (by decide +kernel)) (Block.ok.part holds22_21 0 3342 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.part data22_20 210 3517)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_20 210 3517 (by decide +kernel))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_19 629 3292) (Block.part data22_20 0 210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 629 3292 (by decide +kernel)) (Block.ok.part holds22_20 0 210 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_18 958 2963) (Block.part data22_19 0 629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 958 2963 (by decide +kernel)) (Block.ok.part holds22_19 0 629 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_17 1274 2647) (Block.part data22_18 0 958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 1274 2647 (by decide +kernel)) (Block.ok.part holds22_18 0 958 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_16 1648 2273) (Block.part data22_17 0 1274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 1648 2273 (by decide +kernel)) (Block.ok.part holds22_17 0 1274 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_15 2015 1907) (Block.part data22_16 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 2015 1907 (by decide +kernel)) (Block.ok.part holds22_16 0 1648 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_14 2290 1631) (Block.part data22_15 0 2015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 2290 1631 (by decide +kernel)) (Block.ok.part holds22_15 0 2015 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_13 2570 1351) (Block.part data22_14 0 2290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2570 1351 (by decide +kernel)) (Block.ok.part holds22_14 0 2290 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_12 3096 825) (Block.part data22_13 0 2570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 3096 825 (by decide +kernel)) (Block.ok.part holds22_13 0 2570 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_11 3491 430) (Block.part data22_12 0 3096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3491 430 (by decide +kernel)) (Block.ok.part holds22_12 0 3096 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.part data22_11 85 3406)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_11 85 3406 (by decide +kernel))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_10 612 3310) (Block.part data22_11 0 85))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 612 3310 (by decide +kernel)) (Block.ok.part holds22_11 0 85 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 1198 2723) (Block.part data22_10 0 612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1198 2723 (by decide +kernel)) (Block.ok.part holds22_10 0 612 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 1943 1978) (Block.part data22_9 0 1198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1943 1978 (by decide +kernel)) (Block.ok.part holds22_9 0 1198 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 2757 1164) (Block.part data22_8 0 1943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2757 1164 (by decide +kernel)) (Block.ok.part holds22_8 0 1943 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 3498 423) (Block.part data22_7 0 2757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3498 423 (by decide +kernel)) (Block.ok.part holds22_7 0 2757 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.part data22_6 217 3281)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 217 3281 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 674 3248) (Block.part data22_6 0 217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 674 3248 (by decide +kernel)) (Block.ok.part holds22_6 0 217 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1233 2688) (Block.part data22_5 0 674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1233 2688 (by decide +kernel)) (Block.ok.part holds22_5 0 674 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 1762 2159) (Block.part data22_4 0 1233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1762 2159 (by decide +kernel)) (Block.ok.part holds22_4 0 1233 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2194 1727) (Block.part data22_3 0 1762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2194 1727 (by decide +kernel)) (Block.ok.part holds22_3 0 1762 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2740 1181) (Block.part data22_2 0 2194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2740 1181 (by decide +kernel)) (Block.ok.part holds22_2 0 2194 (by decide +kernel)))
