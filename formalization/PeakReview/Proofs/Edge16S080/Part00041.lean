module

public import PeakReview.Proofs.Edge16S080.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,510 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_31 2794 1230) (Block.part data21_32 0 2161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 2794 1230 (by decide +kernel)) (Block.ok.part holds21_32 0 2161 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_30 3385 640) (Block.part data21_31 0 2794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 3385 640 (by decide +kernel)) (Block.ok.part holds21_31 0 2794 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_29 3899 125) (Block.part data21_30 0 3385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 3899 125 (by decide +kernel)) (Block.ok.part holds21_30 0 3385 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.part data21_29 503 3396)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_29 503 3396 (by decide +kernel))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_28 976 3049) (Block.part data21_29 0 503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 976 3049 (by decide +kernel)) (Block.ok.part holds21_29 0 503 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_27 1315 2709) (Block.part data21_28 0 976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 1315 2709 (by decide +kernel)) (Block.ok.part holds21_28 0 976 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_26 1646 2379) (Block.part data21_27 0 1315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 1646 2379 (by decide +kernel)) (Block.ok.part holds21_27 0 1315 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_25 1833 2191) (Block.part data21_26 0 1646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1833 2191 (by decide +kernel)) (Block.ok.part holds21_26 0 1646 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_24 2256 1769) (Block.part data21_25 0 1833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 2256 1769 (by decide +kernel)) (Block.ok.part holds21_25 0 1833 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_23 2725 1299) (Block.part data21_24 0 2256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 2725 1299 (by decide +kernel)) (Block.ok.part holds21_24 0 2256 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_22 3229 796) (Block.part data21_23 0 2725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3229 796 (by decide +kernel)) (Block.ok.part holds21_23 0 2725 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_21 3711 313) (Block.part data21_22 0 3229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 3711 313 (by decide +kernel)) (Block.ok.part holds21_22 0 3229 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.part data21_21 286 3425)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_21 286 3425 (by decide +kernel))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_20 1032 2993) (Block.part data21_21 0 286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 1032 2993 (by decide +kernel)) (Block.ok.part holds21_21 0 286 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_19 1745 2279) (Block.part data21_20 0 1032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 1745 2279 (by decide +kernel)) (Block.ok.part holds21_20 0 1032 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_18 2474 1551) (Block.part data21_19 0 1745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 2474 1551 (by decide +kernel)) (Block.ok.part holds21_19 0 1745 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_17 3041 983) (Block.part data21_18 0 2474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3041 983 (by decide +kernel)) (Block.ok.part holds21_18 0 2474 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_16 3982 43) (Block.part data21_17 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3982 43 (by decide +kernel)) (Block.ok.part holds21_17 0 3041 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.part data21_16 717 3265)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_16 717 3265 (by decide +kernel))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_15 1311 2713) (Block.part data21_16 0 717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1311 2713 (by decide +kernel)) (Block.ok.part holds21_16 0 717 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_14 1921 2104) (Block.part data21_15 0 1311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1921 2104 (by decide +kernel)) (Block.ok.part holds21_15 0 1311 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_13 2843 1181) (Block.part data21_14 0 1921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2843 1181 (by decide +kernel)) (Block.ok.part holds21_14 0 1921 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_12 3759 266) (Block.part data21_13 0 2843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3759 266 (by decide +kernel)) (Block.ok.part holds21_13 0 2843 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.part data21_12 682 3077)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 682 3077 (by decide +kernel))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_11 1728 2296) (Block.part data21_12 0 682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1728 2296 (by decide +kernel)) (Block.ok.part holds21_12 0 682 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_10 2647 1378) (Block.part data21_11 0 1728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2647 1378 (by decide +kernel)) (Block.ok.part holds21_11 0 1728 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 3536 488) (Block.part data21_10 0 2647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3536 488 (by decide +kernel)) (Block.ok.part holds21_10 0 2647 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.part data21_9 358 3178)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 358 3178 (by decide +kernel))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 1237 2788) (Block.part data21_9 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1237 2788 (by decide +kernel)) (Block.ok.part holds21_9 0 358 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 2184 1840) (Block.part data21_8 0 1237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2184 1840 (by decide +kernel)) (Block.ok.part holds21_8 0 1237 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_6 3059 966) (Block.part data21_7 0 2184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3059 966 (by decide +kernel)) (Block.ok.part holds21_7 0 2184 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 3998 26) (Block.part data21_6 0 3059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3998 26 (by decide +kernel)) (Block.ok.part holds21_6 0 3059 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.part data21_5 931 3067)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 931 3067 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 1800 2225) (Block.part data21_5 0 931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1800 2225 (by decide +kernel)) (Block.ok.part holds21_5 0 931 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 2620 1404) (Block.part data21_4 0 1800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2620 1404 (by decide +kernel)) (Block.ok.part holds21_4 0 1800 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 3498 527) (Block.part data21_3 0 2620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3498 527 (by decide +kernel)) (Block.ok.part holds21_3 0 2620 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_2 501 2997)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 501 2997 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1684 2340) (Block.part data21_2 0 501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1684 2340 (by decide +kernel)) (Block.ok.part holds21_2 0 501 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2940 1084) (Block.part data21_1 0 1684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2940 1084 (by decide +kernel)) (Block.ok.part holds21_1 0 1684 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2940)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2940 (by decide +kernel))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.part data20_62 539 3473)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_62 539 3473 (by decide +kernel))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part data20_61 944 3068) (Block.part data20_62 0 539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_61 944 3068 (by decide +kernel)) (Block.ok.part holds20_62 0 539 (by decide +kernel)))
