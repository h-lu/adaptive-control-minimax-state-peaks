module

public import PeakReview.Proofs.Press12.Part00198

/-! Terminal root 12. The kernel checks every transition on 146,070 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds31_29 : Block.ok 12 data31_29 :=
  Block.pass (b := (Block.add (Block.part data32_34 2324 1748) (Block.part data32_35 0 3095))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_34 2324 1748 (by decide +kernel)) (Block.ok.part holds32_35 0 3095 (by decide +kernel)))

theorem holds31_28 : Block.ok 12 data31_28 :=
  Block.pass (b := (Block.add (Block.part data32_33 1610 2462) (Block.part data32_34 0 2324))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_33 1610 2462 (by decide +kernel)) (Block.ok.part holds32_34 0 2324 (by decide +kernel)))

theorem holds31_27 : Block.ok 12 data31_27 :=
  Block.pass (b := (Block.add (Block.part data32_32 921 3151) (Block.part data32_33 0 1610))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_32 921 3151 (by decide +kernel)) (Block.ok.part holds32_33 0 1610 (by decide +kernel)))

theorem holds31_26 : Block.ok 12 data31_26 :=
  Block.pass (b := (Block.add (Block.part data32_31 215 3857) (Block.part data32_32 0 921))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_31 215 3857 (by decide +kernel)) (Block.ok.part holds32_32 0 921 (by decide +kernel)))

theorem holds31_25 : Block.ok 12 data31_25 :=
  Block.pass (b := (Block.add (Block.part data32_29 3532 540) (Block.add data32_30 (Block.part data32_31 0 215)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_29 3532 540 (by decide +kernel)) (Block.ok.add holds32_30 (Block.ok.part holds32_31 0 215 (by decide +kernel))))

theorem holds31_24 : Block.ok 12 data31_24 :=
  Block.pass (b := (Block.add (Block.part data32_28 2889 1183) (Block.part data32_29 0 3532))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_28 2889 1183 (by decide +kernel)) (Block.ok.part holds32_29 0 3532 (by decide +kernel)))

theorem holds31_23 : Block.ok 12 data31_23 :=
  Block.pass (b := (Block.add (Block.part data32_27 2246 1826) (Block.part data32_28 0 2889))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_27 2246 1826 (by decide +kernel)) (Block.ok.part holds32_28 0 2889 (by decide +kernel)))

theorem holds31_22 : Block.ok 12 data31_22 :=
  Block.pass (b := (Block.add (Block.part data32_26 1392 2680) (Block.part data32_27 0 2246))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_26 1392 2680 (by decide +kernel)) (Block.ok.part holds32_27 0 2246 (by decide +kernel)))

theorem holds31_21 : Block.ok 12 data31_21 :=
  Block.pass (b := (Block.add (Block.part data32_25 639 3433) (Block.part data32_26 0 1392))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_25 639 3433 (by decide +kernel)) (Block.ok.part holds32_26 0 1392 (by decide +kernel)))

theorem holds31_20 : Block.ok 12 data31_20 :=
  Block.pass (b := (Block.add (Block.part data32_23 3868 204) (Block.add data32_24 (Block.part data32_25 0 639)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_23 3868 204 (by decide +kernel)) (Block.ok.add holds32_24 (Block.ok.part holds32_25 0 639 (by decide +kernel))))

theorem holds31_19 : Block.ok 12 data31_19 :=
  Block.pass (b := (Block.add (Block.part data32_22 3035 1037) (Block.part data32_23 0 3868))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_22 3035 1037 (by decide +kernel)) (Block.ok.part holds32_23 0 3868 (by decide +kernel)))

theorem holds31_18 : Block.ok 12 data31_18 :=
  Block.pass (b := (Block.add (Block.part data32_21 2147 1924) (Block.part data32_22 0 3035))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_21 2147 1924 (by decide +kernel)) (Block.ok.part holds32_22 0 3035 (by decide +kernel)))

theorem holds31_17 : Block.ok 12 data31_17 :=
  Block.pass (b := (Block.add (Block.part data32_20 1346 2726) (Block.part data32_21 0 2147))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_20 1346 2726 (by decide +kernel)) (Block.ok.part holds32_21 0 2147 (by decide +kernel)))

theorem holds31_16 : Block.ok 12 data31_16 :=
  Block.pass (b := (Block.add (Block.part data32_19 483 3589) (Block.part data32_20 0 1346))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_19 483 3589 (by decide +kernel)) (Block.ok.part holds32_20 0 1346 (by decide +kernel)))

theorem holds31_15 : Block.ok 12 data31_15 :=
  Block.pass (b := (Block.add (Block.part data32_17 3763 309) (Block.add data32_18 (Block.part data32_19 0 483)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_17 3763 309 (by decide +kernel)) (Block.ok.add holds32_18 (Block.ok.part holds32_19 0 483 (by decide +kernel))))

theorem holds31_14 : Block.ok 12 data31_14 :=
  Block.pass (b := (Block.add (Block.part data32_16 2984 1088) (Block.part data32_17 0 3763))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_16 2984 1088 (by decide +kernel)) (Block.ok.part holds32_17 0 3763 (by decide +kernel)))

theorem holds31_13 : Block.ok 12 data31_13 :=
  Block.pass (b := (Block.add (Block.part data32_15 2303 1769) (Block.part data32_16 0 2984))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_15 2303 1769 (by decide +kernel)) (Block.ok.part holds32_16 0 2984 (by decide +kernel)))

theorem holds31_12 : Block.ok 12 data31_12 :=
  Block.pass (b := (Block.add (Block.part data32_14 1523 2549) (Block.part data32_15 0 2303))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_14 1523 2549 (by decide +kernel)) (Block.ok.part holds32_15 0 2303 (by decide +kernel)))

theorem holds31_11 : Block.ok 12 data31_11 :=
  Block.pass (b := (Block.add (Block.part data32_13 961 3111) (Block.part data32_14 0 1523))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_13 961 3111 (by decide +kernel)) (Block.ok.part holds32_14 0 1523 (by decide +kernel)))

theorem holds31_10 : Block.ok 12 data31_10 :=
  Block.pass (b := (Block.add (Block.part data32_12 221 3851) (Block.part data32_13 0 961))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_12 221 3851 (by decide +kernel)) (Block.ok.part holds32_13 0 961 (by decide +kernel)))

theorem holds31_9 : Block.ok 12 data31_9 :=
  Block.pass (b := (Block.add (Block.part data32_10 3677 395) (Block.add data32_11 (Block.part data32_12 0 221)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_10 3677 395 (by decide +kernel)) (Block.ok.add holds32_11 (Block.ok.part holds32_12 0 221 (by decide +kernel))))

theorem holds31_8 : Block.ok 12 data31_8 :=
  Block.pass (b := (Block.add (Block.part data32_9 3029 1043) (Block.part data32_10 0 3677))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_9 3029 1043 (by decide +kernel)) (Block.ok.part holds32_10 0 3677 (by decide +kernel)))

theorem holds31_7 : Block.ok 12 data31_7 :=
  Block.pass (b := (Block.add (Block.part data32_8 2388 1684) (Block.part data32_9 0 3029))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_8 2388 1684 (by decide +kernel)) (Block.ok.part holds32_9 0 3029 (by decide +kernel)))

theorem holds31_6 : Block.ok 12 data31_6 :=
  Block.pass (b := (Block.add (Block.part data32_7 1683 2389) (Block.part data32_8 0 2388))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_7 1683 2389 (by decide +kernel)) (Block.ok.part holds32_8 0 2388 (by decide +kernel)))

theorem holds31_5 : Block.ok 12 data31_5 :=
  Block.pass (b := (Block.add (Block.part data32_6 897 3175) (Block.part data32_7 0 1683))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_6 897 3175 (by decide +kernel)) (Block.ok.part holds32_7 0 1683 (by decide +kernel)))

theorem holds31_4 : Block.ok 12 data31_4 :=
  Block.pass (b := (Block.add (Block.part data32_5 62 4010) (Block.part data32_6 0 897))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_5 62 4010 (by decide +kernel)) (Block.ok.part holds32_6 0 897 (by decide +kernel)))

theorem holds31_3 : Block.ok 12 data31_3 :=
  Block.pass (b := (Block.add (Block.part data32_3 3146 926) (Block.add data32_4 (Block.part data32_5 0 62)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_3 3146 926 (by decide +kernel)) (Block.ok.add holds32_4 (Block.ok.part holds32_5 0 62 (by decide +kernel))))

theorem holds31_2 : Block.ok 12 data31_2 :=
  Block.pass (b := (Block.add (Block.part data32_2 2024 2048) (Block.part data32_3 0 3146))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_2 2024 2048 (by decide +kernel)) (Block.ok.part holds32_3 0 3146 (by decide +kernel)))

theorem holds31_1 : Block.ok 12 data31_1 :=
  Block.pass (b := (Block.add (Block.part data32_1 1033 3039) (Block.part data32_2 0 2024))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_1 1033 3039 (by decide +kernel)) (Block.ok.part holds32_2 0 2024 (by decide +kernel)))

theorem holds31_0 : Block.ok 12 data31_0 :=
  Block.pass (b := (Block.add data32_0 (Block.part data32_1 0 1033))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds32_0 (Block.ok.part holds32_1 0 1033 (by decide +kernel)))

theorem holds30_60 : Block.ok 12 data30_60 :=
  Block.pass (b := (Block.add (Block.part data31_71 3364 696) data31_72)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_71 3364 696 (by decide +kernel)) holds31_72)

theorem holds30_59 : Block.ok 12 data30_59 :=
  Block.pass (b := (Block.add (Block.part data31_70 2712 1348) (Block.part data31_71 0 3364))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_70 2712 1348 (by decide +kernel)) (Block.ok.part holds31_71 0 3364 (by decide +kernel)))

theorem holds30_58 : Block.ok 12 data30_58 :=
  Block.pass (b := (Block.add (Block.part data31_69 1944 2116) (Block.part data31_70 0 2712))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_69 1944 2116 (by decide +kernel)) (Block.ok.part holds31_70 0 2712 (by decide +kernel)))

theorem holds30_57 : Block.ok 12 data30_57 :=
  Block.pass (b := (Block.add (Block.part data31_68 1231 2829) (Block.part data31_69 0 1944))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_68 1231 2829 (by decide +kernel)) (Block.ok.part holds31_69 0 1944 (by decide +kernel)))

theorem holds30_56 : Block.ok 12 data30_56 :=
  Block.pass (b := (Block.add (Block.part data31_67 420 3640) (Block.part data31_68 0 1231))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_67 420 3640 (by decide +kernel)) (Block.ok.part holds31_68 0 1231 (by decide +kernel)))

theorem holds30_55 : Block.ok 12 data30_55 :=
  Block.pass (b := (Block.add (Block.part data31_65 3768 292) (Block.add data31_66 (Block.part data31_67 0 420)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_65 3768 292 (by decide +kernel)) (Block.ok.add holds31_66 (Block.ok.part holds31_67 0 420 (by decide +kernel))))
