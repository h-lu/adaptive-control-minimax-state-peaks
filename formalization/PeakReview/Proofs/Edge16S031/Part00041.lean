module

public import PeakReview.Proofs.Edge16S031.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,643 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_23 839 3164) (Block.part data22_24 0 341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 839 3164 (by decide +kernel)) (Block.ok.part holds22_24 0 341 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_22 1333 2669) (Block.part data22_23 0 839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 1333 2669 (by decide +kernel)) (Block.ok.part holds22_23 0 839 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_21 1906 2096) (Block.part data22_22 0 1333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 1906 2096 (by decide +kernel)) (Block.ok.part holds22_22 0 1333 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_20 2404 1599) (Block.part data22_21 0 1906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 2404 1599 (by decide +kernel)) (Block.ok.part holds22_21 0 1906 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_19 2755 1247) (Block.part data22_20 0 2404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2755 1247 (by decide +kernel)) (Block.ok.part holds22_20 0 2404 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_18 3133 870) (Block.part data22_19 0 2755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 3133 870 (by decide +kernel)) (Block.ok.part holds22_19 0 2755 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_17 3409 593) (Block.part data22_18 0 3133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 3409 593 (by decide +kernel)) (Block.ok.part holds22_18 0 3133 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_16 3814 188) (Block.part data22_17 0 3409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 3814 188 (by decide +kernel)) (Block.ok.part holds22_17 0 3409 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.part data22_16 75 3739)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_16 75 3739 (by decide +kernel))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_15 303 3700) (Block.part data22_16 0 75))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 303 3700 (by decide +kernel)) (Block.ok.part holds22_16 0 75 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 570 3432) (Block.part data22_15 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 570 3432 (by decide +kernel)) (Block.ok.part holds22_15 0 303 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_13 922 3080) (Block.part data22_14 0 570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 922 3080 (by decide +kernel)) (Block.ok.part holds22_14 0 570 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_12 1259 2744) (Block.part data22_13 0 922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1259 2744 (by decide +kernel)) (Block.ok.part holds22_13 0 922 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_11 1605 2397) (Block.part data22_12 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1605 2397 (by decide +kernel)) (Block.ok.part holds22_12 0 1259 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_10 1837 2166) (Block.part data22_11 0 1605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1837 2166 (by decide +kernel)) (Block.ok.part holds22_11 0 1605 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 2161 1841) (Block.part data22_10 0 1837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2161 1841 (by decide +kernel)) (Block.ok.part holds22_10 0 1837 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 2482 1520) (Block.part data22_9 0 2161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2482 1520 (by decide +kernel)) (Block.ok.part holds22_9 0 2161 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 2883 1120) (Block.part data22_8 0 2482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2883 1120 (by decide +kernel)) (Block.ok.part holds22_8 0 2482 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 3306 696) (Block.part data22_7 0 2883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3306 696 (by decide +kernel)) (Block.ok.part holds22_7 0 2883 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 3807 196) (Block.part data22_6 0 3306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3807 196 (by decide +kernel)) (Block.ok.part holds22_6 0 3306 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_5 297 3510)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 297 3510 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 765 3237) (Block.part data22_5 0 297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 765 3237 (by decide +kernel)) (Block.ok.part holds22_5 0 297 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 1239 2763) (Block.part data22_4 0 765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1239 2763 (by decide +kernel)) (Block.ok.part holds22_4 0 765 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 1717 2286) (Block.part data22_3 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1717 2286 (by decide +kernel)) (Block.ok.part holds22_3 0 1239 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2357 1645) (Block.part data22_2 0 1717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2357 1645 (by decide +kernel)) (Block.ok.part holds22_2 0 1717 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3166 836) (Block.part data22_1 0 2357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3166 836 (by decide +kernel)) (Block.ok.part holds22_1 0 2357 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3166)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3166 (by decide +kernel))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.part data21_48 1026 2956)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_48 1026 2956 (by decide +kernel))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_47 1771 2211) (Block.part data21_48 0 1026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 1771 2211 (by decide +kernel)) (Block.ok.part holds21_48 0 1026 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_46 2316 1666) (Block.part data21_47 0 1771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 2316 1666 (by decide +kernel)) (Block.ok.part holds21_47 0 1771 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_45 2813 1169) (Block.part data21_46 0 2316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 2813 1169 (by decide +kernel)) (Block.ok.part holds21_46 0 2316 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_44 3316 666) (Block.part data21_45 0 2813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 3316 666 (by decide +kernel)) (Block.ok.part holds21_45 0 2813 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_43 3873 109) (Block.part data21_44 0 3316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 3873 109 (by decide +kernel)) (Block.ok.part holds21_44 0 3316 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.part data21_43 410 3463)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_43 410 3463 (by decide +kernel))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_42 811 3171) (Block.part data21_43 0 410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 811 3171 (by decide +kernel)) (Block.ok.part holds21_43 0 410 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_41 1181 2801) (Block.part data21_42 0 811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 1181 2801 (by decide +kernel)) (Block.ok.part holds21_42 0 811 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_40 1665 2317) (Block.part data21_41 0 1181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 1665 2317 (by decide +kernel)) (Block.ok.part holds21_41 0 1181 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_39 2279 1703) (Block.part data21_40 0 1665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 2279 1703 (by decide +kernel)) (Block.ok.part holds21_40 0 1665 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_38 2639 1343) (Block.part data21_39 0 2279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 2639 1343 (by decide +kernel)) (Block.ok.part holds21_39 0 2279 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_37 3124 858) (Block.part data21_38 0 2639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 3124 858 (by decide +kernel)) (Block.ok.part holds21_38 0 2639 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_36 3839 143) (Block.part data21_37 0 3124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 3839 143 (by decide +kernel)) (Block.ok.part holds21_37 0 3124 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.part data21_36 481 3358)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_36 481 3358 (by decide +kernel))
