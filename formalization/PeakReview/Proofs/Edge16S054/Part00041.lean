module

public import PeakReview.Proofs.Edge16S054.Part00034

/-! Terminal root 16. The kernel checks every transition on 166,275 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.part data22_17 382 3275)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_17 382 3275 (by decide +kernel))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_16 933 3055) (Block.part data22_17 0 382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 933 3055 (by decide +kernel)) (Block.ok.part holds22_17 0 382 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_15 1461 2527) (Block.part data22_16 0 933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1461 2527 (by decide +kernel)) (Block.ok.part holds22_16 0 933 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_14 1965 2023) (Block.part data22_15 0 1461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1965 2023 (by decide +kernel)) (Block.ok.part holds22_15 0 1461 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_13 2391 1596) (Block.part data22_14 0 1965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2391 1596 (by decide +kernel)) (Block.ok.part holds22_14 0 1965 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_12 2950 1038) (Block.part data22_13 0 2391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2950 1038 (by decide +kernel)) (Block.ok.part holds22_13 0 2391 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_11 3456 532) (Block.part data22_12 0 2950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3456 532 (by decide +kernel)) (Block.ok.part holds22_12 0 2950 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_10 3857 131) (Block.part data22_11 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3857 131 (by decide +kernel)) (Block.ok.part holds22_11 0 3456 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.part data22_10 465 3392)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 465 3392 (by decide +kernel))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_9 1156 2832) (Block.part data22_10 0 465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1156 2832 (by decide +kernel)) (Block.ok.part holds22_10 0 465 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 1676 2312) (Block.part data22_9 0 1156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1676 2312 (by decide +kernel)) (Block.ok.part holds22_9 0 1156 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 2142 1846) (Block.part data22_8 0 1676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2142 1846 (by decide +kernel)) (Block.ok.part holds22_8 0 1676 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 2879 1108) (Block.part data22_7 0 2142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2879 1108 (by decide +kernel)) (Block.ok.part holds22_7 0 2142 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 3854 134) (Block.part data22_6 0 2879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3854 134 (by decide +kernel)) (Block.ok.part holds22_6 0 2879 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.part data22_5 979 2875)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 979 2875 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 2022 1966) (Block.part data22_5 0 979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2022 1966 (by decide +kernel)) (Block.ok.part holds22_5 0 979 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 3120 868) (Block.part data22_4 0 2022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3120 868 (by decide +kernel)) (Block.ok.part holds22_4 0 2022 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.part data22_3 184 2936)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 184 2936 (by decide +kernel))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 1042 2946) (Block.part data22_3 0 184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1042 2946 (by decide +kernel)) (Block.ok.part holds22_3 0 184 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2072 1916) (Block.part data22_2 0 1042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2072 1916 (by decide +kernel)) (Block.ok.part holds22_2 0 1042 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2990 997) (Block.part data22_1 0 2072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2990 997 (by decide +kernel)) (Block.ok.part holds22_1 0 2072 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2990)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2990 (by decide +kernel))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.part data21_41 1316 2625)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_41 1316 2625 (by decide +kernel))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_40 2502 1439) (Block.part data21_41 0 1316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 2502 1439 (by decide +kernel)) (Block.ok.part holds21_41 0 1316 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_39 3505 436) (Block.part data21_40 0 2502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 3505 436 (by decide +kernel)) (Block.ok.part holds21_40 0 2502 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.part data21_39 460 3045)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_39 460 3045 (by decide +kernel))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_38 1392 2549) (Block.part data21_39 0 460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 1392 2549 (by decide +kernel)) (Block.ok.part holds21_39 0 460 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_37 2253 1688) (Block.part data21_38 0 1392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 2253 1688 (by decide +kernel)) (Block.ok.part holds21_38 0 1392 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_36 2988 953) (Block.part data21_37 0 2253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 2988 953 (by decide +kernel)) (Block.ok.part holds21_37 0 2253 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_35 3600 341) (Block.part data21_36 0 2988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 3600 341 (by decide +kernel)) (Block.ok.part holds21_36 0 2988 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.part data21_35 264 3336)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_35 264 3336 (by decide +kernel))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_34 873 3068) (Block.part data21_35 0 264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 873 3068 (by decide +kernel)) (Block.ok.part holds21_35 0 264 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_33 1306 2635) (Block.part data21_34 0 873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 1306 2635 (by decide +kernel)) (Block.ok.part holds21_34 0 873 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_32 1700 2241) (Block.part data21_33 0 1306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 1700 2241 (by decide +kernel)) (Block.ok.part holds21_33 0 1306 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_31 2066 1875) (Block.part data21_32 0 1700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 2066 1875 (by decide +kernel)) (Block.ok.part holds21_32 0 1700 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_30 2396 1545) (Block.part data21_31 0 2066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 2396 1545 (by decide +kernel)) (Block.ok.part holds21_31 0 2066 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_29 2680 1261) (Block.part data21_30 0 2396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 2680 1261 (by decide +kernel)) (Block.ok.part holds21_30 0 2396 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_28 3004 936) (Block.part data21_29 0 2680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 3004 936 (by decide +kernel)) (Block.ok.part holds21_29 0 2680 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_27 3368 573) (Block.part data21_28 0 3004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 3368 573 (by decide +kernel)) (Block.ok.part holds21_28 0 3004 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_26 3836 105) (Block.part data21_27 0 3368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 3836 105 (by decide +kernel)) (Block.ok.part holds21_27 0 3368 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.part data21_26 343 3493)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_26 343 3493 (by decide +kernel))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_25 585 3356) (Block.part data21_26 0 343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 585 3356 (by decide +kernel)) (Block.ok.part holds21_26 0 343 (by decide +kernel)))
