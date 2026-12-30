module

public import PeakReview.Proofs.Edge16S093.Part00034

/-! Terminal root 16. The kernel checks every transition on 165,339 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_17 466 3465) (Block.part data23_18 0 825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 466 3465 (by decide +kernel)) (Block.ok.part holds23_18 0 825 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_16 86 3845) (Block.part data23_17 0 466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 86 3845 (by decide +kernel)) (Block.ok.part holds23_17 0 466 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_14 3662 269) (Block.add data23_15 (Block.part data23_16 0 86)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 3662 269 (by decide +kernel)) (Block.ok.add holds23_15 (Block.ok.part holds23_16 0 86 (by decide +kernel))))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_13 3507 424) (Block.part data23_14 0 3662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 3507 424 (by decide +kernel)) (Block.ok.part holds23_14 0 3662 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_12 3372 559) (Block.part data23_13 0 3507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 3372 559 (by decide +kernel)) (Block.ok.part holds23_13 0 3507 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_11 3257 674) (Block.part data23_12 0 3372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 3257 674 (by decide +kernel)) (Block.ok.part holds23_12 0 3372 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_10 3192 739) (Block.part data23_11 0 3257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 3192 739 (by decide +kernel)) (Block.ok.part holds23_11 0 3257 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_9 3259 672) (Block.part data23_10 0 3192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 3259 672 (by decide +kernel)) (Block.ok.part holds23_10 0 3192 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_8 3494 437) (Block.part data23_9 0 3259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 3494 437 (by decide +kernel)) (Block.ok.part holds23_9 0 3259 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_7 3832 99) (Block.part data23_8 0 3494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 3832 99 (by decide +kernel)) (Block.ok.part holds23_8 0 3494 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.part data23_7 55 3777)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_7 55 3777 (by decide +kernel))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 382 3549) (Block.part data23_7 0 55))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 382 3549 (by decide +kernel)) (Block.ok.part holds23_7 0 55 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 932 2999) (Block.part data23_6 0 382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 932 2999 (by decide +kernel)) (Block.ok.part holds23_6 0 382 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 1737 2194) (Block.part data23_5 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1737 2194 (by decide +kernel)) (Block.ok.part holds23_5 0 932 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 2587 1344) (Block.part data23_4 0 1737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2587 1344 (by decide +kernel)) (Block.ok.part holds23_4 0 1737 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 3041 890) (Block.part data23_3 0 2587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3041 890 (by decide +kernel)) (Block.ok.part holds23_3 0 2587 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 3681 250) (Block.part data23_2 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3681 250 (by decide +kernel)) (Block.ok.part holds23_2 0 3041 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.part data23_1 956 2725)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 956 2725 (by decide +kernel))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2270 1661) (Block.part data23_1 0 956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2270 1661 (by decide +kernel)) (Block.ok.part holds23_1 0 956 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2270)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2270 (by decide +kernel))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_33 2767 1172) data22_34)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 2767 1172 (by decide +kernel)) holds22_34)

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_32 1617 2322) (Block.part data22_33 0 2767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 1617 2322 (by decide +kernel)) (Block.ok.part holds22_33 0 2767 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_31 613 3327) (Block.part data22_32 0 1617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 613 3327 (by decide +kernel)) (Block.ok.part holds22_32 0 1617 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_29 3755 184) (Block.add data22_30 (Block.part data22_31 0 613)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 3755 184 (by decide +kernel)) (Block.ok.add holds22_30 (Block.ok.part holds22_31 0 613 (by decide +kernel))))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_28 2923 1016) (Block.part data22_29 0 3755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 2923 1016 (by decide +kernel)) (Block.ok.part holds22_29 0 3755 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_27 2107 1833) (Block.part data22_28 0 2923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 2107 1833 (by decide +kernel)) (Block.ok.part holds22_28 0 2923 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_26 1547 2392) (Block.part data22_27 0 2107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1547 2392 (by decide +kernel)) (Block.ok.part holds22_27 0 2107 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_25 1102 2837) (Block.part data22_26 0 1547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 1102 2837 (by decide +kernel)) (Block.ok.part holds22_26 0 1547 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_24 610 3330) (Block.part data22_25 0 1102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 610 3330 (by decide +kernel)) (Block.ok.part holds22_25 0 1102 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_23 4 3935) (Block.part data22_24 0 610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 4 3935 (by decide +kernel)) (Block.ok.part holds22_24 0 610 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_21 3446 493) (Block.add data22_22 (Block.part data22_23 0 4)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 3446 493 (by decide +kernel)) (Block.ok.add holds22_22 (Block.ok.part holds22_23 0 4 (by decide +kernel))))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_20 3103 837) (Block.part data22_21 0 3446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3103 837 (by decide +kernel)) (Block.ok.part holds22_21 0 3446 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_19 2846 1093) (Block.part data22_20 0 3103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2846 1093 (by decide +kernel)) (Block.ok.part holds22_20 0 3103 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_18 2719 1220) (Block.part data22_19 0 2846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 2719 1220 (by decide +kernel)) (Block.ok.part holds22_19 0 2846 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_17 2787 1153) (Block.part data22_18 0 2719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2787 1153 (by decide +kernel)) (Block.ok.part holds22_18 0 2719 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_16 2987 952) (Block.part data22_17 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2987 952 (by decide +kernel)) (Block.ok.part holds22_17 0 2787 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_15 3294 645) (Block.part data22_16 0 2987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3294 645 (by decide +kernel)) (Block.ok.part holds22_16 0 2987 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_14 3641 298) (Block.part data22_15 0 3294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3641 298 (by decide +kernel)) (Block.ok.part holds22_15 0 3294 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.part data22_14 38 3603)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_14 38 3603 (by decide +kernel))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_13 408 3532) (Block.part data22_14 0 38))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 408 3532 (by decide +kernel)) (Block.ok.part holds22_14 0 38 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_12 865 3074) (Block.part data22_13 0 408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 865 3074 (by decide +kernel)) (Block.ok.part holds22_13 0 408 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_11 1408 2531) (Block.part data22_12 0 865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1408 2531 (by decide +kernel)) (Block.ok.part holds22_12 0 865 (by decide +kernel)))
