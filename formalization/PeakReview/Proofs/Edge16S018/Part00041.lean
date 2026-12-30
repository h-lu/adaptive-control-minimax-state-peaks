module

public import PeakReview.Proofs.Edge16S018.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,572 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_21 1188 2766) (Block.part data22_22 0 813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 1188 2766 (by decide +kernel)) (Block.ok.part holds22_22 0 813 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_20 1640 2313) (Block.part data22_21 0 1188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 1640 2313 (by decide +kernel)) (Block.ok.part holds22_21 0 1188 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_19 2042 1912) (Block.part data22_20 0 1640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2042 1912 (by decide +kernel)) (Block.ok.part holds22_20 0 1640 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_18 2406 1547) (Block.part data22_19 0 2042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 2406 1547 (by decide +kernel)) (Block.ok.part holds22_19 0 2042 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_17 2622 1332) (Block.part data22_18 0 2406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 2622 1332 (by decide +kernel)) (Block.ok.part holds22_18 0 2406 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_16 2956 997) (Block.part data22_17 0 2622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2956 997 (by decide +kernel)) (Block.ok.part holds22_17 0 2622 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_15 3191 763) (Block.part data22_16 0 2956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3191 763 (by decide +kernel)) (Block.ok.part holds22_16 0 2956 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 3539 415) (Block.part data22_15 0 3191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3539 415 (by decide +kernel)) (Block.ok.part holds22_15 0 3191 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.part data22_14 73 3466)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_14 73 3466 (by decide +kernel))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_13 507 3446) (Block.part data22_14 0 73))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 507 3446 (by decide +kernel)) (Block.ok.part holds22_14 0 73 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_12 873 3081) (Block.part data22_13 0 507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 873 3081 (by decide +kernel)) (Block.ok.part holds22_13 0 507 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_11 1217 2736) (Block.part data22_12 0 873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1217 2736 (by decide +kernel)) (Block.ok.part holds22_12 0 873 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_10 1484 2470) (Block.part data22_11 0 1217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1484 2470 (by decide +kernel)) (Block.ok.part holds22_11 0 1217 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_9 1684 2269) (Block.part data22_10 0 1484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1684 2269 (by decide +kernel)) (Block.ok.part holds22_10 0 1484 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_8 1903 2051) (Block.part data22_9 0 1684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1903 2051 (by decide +kernel)) (Block.ok.part holds22_9 0 1684 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 2211 1743) (Block.part data22_8 0 1903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2211 1743 (by decide +kernel)) (Block.ok.part holds22_8 0 1903 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 2440 1513) (Block.part data22_7 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2440 1513 (by decide +kernel)) (Block.ok.part holds22_7 0 2211 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 2660 1294) (Block.part data22_6 0 2440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2660 1294 (by decide +kernel)) (Block.ok.part holds22_6 0 2440 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 2878 1075) (Block.part data22_5 0 2660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2878 1075 (by decide +kernel)) (Block.ok.part holds22_5 0 2660 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2995 959) (Block.part data22_4 0 2878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2995 959 (by decide +kernel)) (Block.ok.part holds22_4 0 2878 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 3235 718) (Block.part data22_3 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3235 718 (by decide +kernel)) (Block.ok.part holds22_3 0 2995 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3494 460) (Block.part data22_2 0 3235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3494 460 (by decide +kernel)) (Block.ok.part holds22_2 0 3235 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3893 60) (Block.part data22_1 0 3494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3893 60 (by decide +kernel)) (Block.ok.part holds22_1 0 3494 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3893)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3893 (by decide +kernel))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.part data21_53 901 3070)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_53 901 3070 (by decide +kernel))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_52 1526 2444) (Block.part data21_53 0 901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 1526 2444 (by decide +kernel)) (Block.ok.part holds21_53 0 901 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_51 2025 1945) (Block.part data21_52 0 1526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 2025 1945 (by decide +kernel)) (Block.ok.part holds21_52 0 1526 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_50 2460 1510) (Block.part data21_51 0 2025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 2460 1510 (by decide +kernel)) (Block.ok.part holds21_51 0 2025 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_49 2923 1047) (Block.part data21_50 0 2460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 2923 1047 (by decide +kernel)) (Block.ok.part holds21_50 0 2460 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_48 3352 618) (Block.part data21_49 0 2923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 3352 618 (by decide +kernel)) (Block.ok.part holds21_49 0 2923 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_47 3813 158) (Block.part data21_48 0 3352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 3813 158 (by decide +kernel)) (Block.ok.part holds21_48 0 3352 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.part data21_47 261 3552)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_47 261 3552 (by decide +kernel))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_46 585 3385) (Block.part data21_47 0 261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 585 3385 (by decide +kernel)) (Block.ok.part holds21_47 0 261 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_45 824 3146) (Block.part data21_46 0 585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 824 3146 (by decide +kernel)) (Block.ok.part holds21_46 0 585 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_44 993 2977) (Block.part data21_45 0 824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 993 2977 (by decide +kernel)) (Block.ok.part holds21_45 0 824 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_43 1404 2566) (Block.part data21_44 0 993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 1404 2566 (by decide +kernel)) (Block.ok.part holds21_44 0 993 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_42 1883 2087) (Block.part data21_43 0 1404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 1883 2087 (by decide +kernel)) (Block.ok.part holds21_43 0 1404 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_41 2488 1482) (Block.part data21_42 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 2488 1482 (by decide +kernel)) (Block.ok.part holds21_42 0 1883 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_40 2957 1014) (Block.part data21_41 0 2488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 2957 1014 (by decide +kernel)) (Block.ok.part holds21_41 0 2488 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_39 3446 524) (Block.part data21_40 0 2957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 3446 524 (by decide +kernel)) (Block.ok.part holds21_40 0 2957 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_38 3876 94) (Block.part data21_39 0 3446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 3876 94 (by decide +kernel)) (Block.ok.part holds21_39 0 3446 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.part data21_38 412 3464)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_38 412 3464 (by decide +kernel))
