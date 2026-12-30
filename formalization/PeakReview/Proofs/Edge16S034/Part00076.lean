module

public import PeakReview.Proofs.Edge16S034.Part00069

/-! Terminal root 16. The kernel checks every transition on 166,232 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S034
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_16 161 3789) (Block.part data18_17 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 161 3789 (by decide +kernel)) (Block.ok.part holds18_17 0 1338 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_14 2877 1073) (Block.add data18_15 (Block.part data18_16 0 161)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2877 1073 (by decide +kernel)) (Block.ok.add holds18_15 (Block.ok.part holds18_16 0 161 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_13 1597 2353) (Block.part data18_14 0 2877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1597 2353 (by decide +kernel)) (Block.ok.part holds18_14 0 2877 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_12 249 3701) (Block.part data18_13 0 1597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 249 3701 (by decide +kernel)) (Block.ok.part holds18_13 0 1597 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 2922 1028) (Block.add data18_11 (Block.part data18_12 0 249)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2922 1028 (by decide +kernel)) (Block.ok.add holds18_11 (Block.ok.part holds18_12 0 249 (by decide +kernel))))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_9 1675 2276) (Block.part data18_10 0 2922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 1675 2276 (by decide +kernel)) (Block.ok.part holds18_10 0 2922 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_8 323 3627) (Block.part data18_9 0 1675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 323 3627 (by decide +kernel)) (Block.ok.part holds18_9 0 1675 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 2860 1090) (Block.add data18_7 (Block.part data18_8 0 323)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 2860 1090 (by decide +kernel)) (Block.ok.add holds18_7 (Block.ok.part holds18_8 0 323 (by decide +kernel))))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 1470 2480) (Block.part data18_6 0 2860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1470 2480 (by decide +kernel)) (Block.ok.part holds18_6 0 2860 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_4 120 3830) (Block.part data18_5 0 1470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 120 3830 (by decide +kernel)) (Block.ok.part holds18_5 0 1470 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2727 1223) (Block.add data18_3 (Block.part data18_4 0 120)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2727 1223 (by decide +kernel)) (Block.ok.add holds18_3 (Block.ok.part holds18_4 0 120 (by decide +kernel))))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1393 2557) (Block.part data18_2 0 2727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1393 2557 (by decide +kernel)) (Block.ok.part holds18_2 0 2727 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1393 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 2425 1545) data17_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2425 1545 (by decide +kernel)) holds17_29)

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 970 3000) (Block.part data17_28 0 2425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 970 3000 (by decide +kernel)) (Block.ok.part holds17_28 0 2425 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_25 3553 416) (Block.add data17_26 (Block.part data17_27 0 970)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 3553 416 (by decide +kernel)) (Block.ok.add holds17_26 (Block.ok.part holds17_27 0 970 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_24 2105 1865) (Block.part data17_25 0 3553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2105 1865 (by decide +kernel)) (Block.ok.part holds17_25 0 3553 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 875 3095) (Block.part data17_24 0 2105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 875 3095 (by decide +kernel)) (Block.ok.part holds17_24 0 2105 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 3592 377) (Block.add data17_22 (Block.part data17_23 0 875)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 3592 377 (by decide +kernel)) (Block.ok.add holds17_22 (Block.ok.part holds17_23 0 875 (by decide +kernel))))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 2556 1414) (Block.part data17_21 0 3592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 2556 1414 (by decide +kernel)) (Block.ok.part holds17_21 0 3592 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 1317 2653) (Block.part data17_20 0 2556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1317 2653 (by decide +kernel)) (Block.ok.part holds17_20 0 2556 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 168 3802) (Block.part data17_19 0 1317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 168 3802 (by decide +kernel)) (Block.ok.part holds17_19 0 1317 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 3055 915) (Block.add data17_17 (Block.part data17_18 0 168)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3055 915 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 168 (by decide +kernel))))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 1903 2067) (Block.part data17_16 0 3055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1903 2067 (by decide +kernel)) (Block.ok.part holds17_16 0 3055 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 839 3131) (Block.part data17_15 0 1903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 839 3131 (by decide +kernel)) (Block.ok.part holds17_15 0 1903 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 3699 270) (Block.add data17_13 (Block.part data17_14 0 839)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3699 270 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 839 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 2603 1367) (Block.part data17_12 0 3699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2603 1367 (by decide +kernel)) (Block.ok.part holds17_12 0 3699 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 1436 2534) (Block.part data17_11 0 2603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1436 2534 (by decide +kernel)) (Block.ok.part holds17_11 0 2603 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 198 3772) (Block.part data17_10 0 1436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 198 3772 (by decide +kernel)) (Block.ok.part holds17_10 0 1436 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 3117 853) (Block.add data17_8 (Block.part data17_9 0 198)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3117 853 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 198 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 2178 1792) (Block.part data17_7 0 3117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2178 1792 (by decide +kernel)) (Block.ok.part holds17_7 0 3117 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 1134 2836) (Block.part data17_6 0 2178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1134 2836 (by decide +kernel)) (Block.ok.part holds17_6 0 2178 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3923 47) (Block.add data17_4 (Block.part data17_5 0 1134)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3923 47 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 1134 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2845 1125) (Block.part data17_3 0 3923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2845 1125 (by decide +kernel)) (Block.ok.part holds17_3 0 3923 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1594 2376) (Block.part data17_2 0 2845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1594 2376 (by decide +kernel)) (Block.ok.part holds17_2 0 2845 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1594 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_21 2160 1787) data16_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 2160 1787 (by decide +kernel)) holds16_22)

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_20 542 3406) (Block.part data16_21 0 2160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 542 3406 (by decide +kernel)) (Block.ok.part holds16_21 0 2160 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 2902 1046) (Block.add data16_19 (Block.part data16_20 0 542)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2902 1046 (by decide +kernel)) (Block.ok.add holds16_19 (Block.ok.part holds16_20 0 542 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 1308 2639) (Block.part data16_18 0 2902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 1308 2639 (by decide +kernel)) (Block.ok.part holds16_18 0 2902 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 3674 273) (Block.add data16_16 (Block.part data16_17 0 1308)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3674 273 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 1308 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 2033 1915) (Block.part data16_15 0 3674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2033 1915 (by decide +kernel)) (Block.ok.part holds16_15 0 3674 (by decide +kernel)))
