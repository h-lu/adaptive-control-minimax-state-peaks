module

public import PeakReview.Proofs.Edge20S014.Part00034

/-! Terminal root 20. The kernel checks every transition on 168,118 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_25 868 3118) (Block.part data17_26 0 1183))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 868 3118 (by decide +kernel)) (Block.ok.part holds17_26 0 1183 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_24 604 3383) (Block.part data17_25 0 868))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 604 3383 (by decide +kernel)) (Block.ok.part holds17_25 0 868 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_23 209 3777) (Block.part data17_24 0 604))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 209 3777 (by decide +kernel)) (Block.ok.part holds17_24 0 604 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_21 3790 196) (Block.add data17_22 (Block.part data17_23 0 209)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 3790 196 (by decide +kernel)) (Block.ok.add holds17_22 (Block.ok.part holds17_23 0 209 (by decide +kernel))))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_20 3460 526) (Block.part data17_21 0 3790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 3460 526 (by decide +kernel)) (Block.ok.part holds17_21 0 3790 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_19 3004 982) (Block.part data17_20 0 3460))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 3004 982 (by decide +kernel)) (Block.ok.part holds17_20 0 3460 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_18 2527 1460) (Block.part data17_19 0 3004))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 2527 1460 (by decide +kernel)) (Block.ok.part holds17_19 0 3004 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_17 1967 2019) (Block.part data17_18 0 2527))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1967 2019 (by decide +kernel)) (Block.ok.part holds17_18 0 2527 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_16 1344 2642) (Block.part data17_17 0 1967))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1344 2642 (by decide +kernel)) (Block.ok.part holds17_17 0 1967 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_15 777 3209) (Block.part data17_16 0 1344))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 777 3209 (by decide +kernel)) (Block.ok.part holds17_16 0 1344 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_14 271 3715) (Block.part data17_15 0 777))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 271 3715 (by decide +kernel)) (Block.ok.part holds17_15 0 777 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_12 3747 240) (Block.add data17_13 (Block.part data17_14 0 271)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3747 240 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 271 (by decide +kernel))))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_11 3285 701) (Block.part data17_12 0 3747))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3285 701 (by decide +kernel)) (Block.ok.part holds17_12 0 3747 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_10 2854 1132) (Block.part data17_11 0 3285))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2854 1132 (by decide +kernel)) (Block.ok.part holds17_11 0 3285 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 2359 1627) (Block.part data17_10 0 2854))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 2359 1627 (by decide +kernel)) (Block.ok.part holds17_10 0 2854 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 1879 2107) (Block.part data17_9 0 2359))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 1879 2107 (by decide +kernel)) (Block.ok.part holds17_9 0 2359 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 1403 2583) (Block.part data17_8 0 1879))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1403 2583 (by decide +kernel)) (Block.ok.part holds17_8 0 1879 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 1097 2890) (Block.part data17_7 0 1403))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1097 2890 (by decide +kernel)) (Block.ok.part holds17_7 0 1403 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 791 3195) (Block.part data17_6 0 1097))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 791 3195 (by decide +kernel)) (Block.ok.part holds17_6 0 1097 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 483 3503) (Block.part data17_5 0 791))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 483 3503 (by decide +kernel)) (Block.ok.part holds17_5 0 791 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 188 3798) (Block.part data17_4 0 483))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 188 3798 (by decide +kernel)) (Block.ok.part holds17_4 0 483 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3926 60) (Block.add data17_2 (Block.part data17_3 0 188)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3926 60 (by decide +kernel)) (Block.ok.add holds17_2 (Block.ok.part holds17_3 0 188 (by decide +kernel))))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3984 2) (Block.part data17_1 0 3926))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3984 2 (by decide +kernel)) (Block.ok.part holds17_1 0 3926 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3984)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3984 (by decide +kernel))

theorem holds15_61 : Block.ok 20 data15_61 :=
  Block.pass (b := (Block.add (Block.part data16_71 3157 847) data16_72)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_71 3157 847 (by decide +kernel)) holds16_72)

theorem holds15_60 : Block.ok 20 data15_60 :=
  Block.pass (b := (Block.add (Block.part data16_70 2415 1589) (Block.part data16_71 0 3157))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_70 2415 1589 (by decide +kernel)) (Block.ok.part holds16_71 0 3157 (by decide +kernel)))

theorem holds15_59 : Block.ok 20 data15_59 :=
  Block.pass (b := (Block.add (Block.part data16_69 1660 2344) (Block.part data16_70 0 2415))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_69 1660 2344 (by decide +kernel)) (Block.ok.part holds16_70 0 2415 (by decide +kernel)))

theorem holds15_58 : Block.ok 20 data15_58 :=
  Block.pass (b := (Block.add (Block.part data16_68 916 3088) (Block.part data16_69 0 1660))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_68 916 3088 (by decide +kernel)) (Block.ok.part holds16_69 0 1660 (by decide +kernel)))

theorem holds15_57 : Block.ok 20 data15_57 :=
  Block.pass (b := (Block.add (Block.part data16_67 187 3817) (Block.part data16_68 0 916))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_67 187 3817 (by decide +kernel)) (Block.ok.part holds16_68 0 916 (by decide +kernel)))

theorem holds15_56 : Block.ok 20 data15_56 :=
  Block.pass (b := (Block.add (Block.part data16_65 3454 550) (Block.add data16_66 (Block.part data16_67 0 187)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_65 3454 550 (by decide +kernel)) (Block.ok.add holds16_66 (Block.ok.part holds16_67 0 187 (by decide +kernel))))

theorem holds15_55 : Block.ok 20 data15_55 :=
  Block.pass (b := (Block.add (Block.part data16_64 2777 1226) (Block.part data16_65 0 3454))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_64 2777 1226 (by decide +kernel)) (Block.ok.part holds16_65 0 3454 (by decide +kernel)))

theorem holds15_54 : Block.ok 20 data15_54 :=
  Block.pass (b := (Block.add (Block.part data16_63 2057 1947) (Block.part data16_64 0 2777))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_63 2057 1947 (by decide +kernel)) (Block.ok.part holds16_64 0 2777 (by decide +kernel)))

theorem holds15_53 : Block.ok 20 data15_53 :=
  Block.pass (b := (Block.add (Block.part data16_62 1357 2647) (Block.part data16_63 0 2057))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_62 1357 2647 (by decide +kernel)) (Block.ok.part holds16_63 0 2057 (by decide +kernel)))

theorem holds15_52 : Block.ok 20 data15_52 :=
  Block.pass (b := (Block.add (Block.part data16_61 625 3379) (Block.part data16_62 0 1357))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_61 625 3379 (by decide +kernel)) (Block.ok.part holds16_62 0 1357 (by decide +kernel)))

theorem holds15_51 : Block.ok 20 data15_51 :=
  Block.pass (b := (Block.add (Block.part data16_60 23 3981) (Block.part data16_61 0 625))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_60 23 3981 (by decide +kernel)) (Block.ok.part holds16_61 0 625 (by decide +kernel)))

theorem holds15_50 : Block.ok 20 data15_50 :=
  Block.pass (b := (Block.add (Block.part data16_58 3505 499) (Block.add data16_59 (Block.part data16_60 0 23)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_58 3505 499 (by decide +kernel)) (Block.ok.add holds16_59 (Block.ok.part holds16_60 0 23 (by decide +kernel))))

theorem holds15_49 : Block.ok 20 data15_49 :=
  Block.pass (b := (Block.add (Block.part data16_57 2947 1057) (Block.part data16_58 0 3505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_57 2947 1057 (by decide +kernel)) (Block.ok.part holds16_58 0 3505 (by decide +kernel)))

theorem holds15_48 : Block.ok 20 data15_48 :=
  Block.pass (b := (Block.add (Block.part data16_56 2416 1587) (Block.part data16_57 0 2947))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_56 2416 1587 (by decide +kernel)) (Block.ok.part holds16_57 0 2947 (by decide +kernel)))

theorem holds15_47 : Block.ok 20 data15_47 :=
  Block.pass (b := (Block.add (Block.part data16_55 1746 2258) (Block.part data16_56 0 2416))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_55 1746 2258 (by decide +kernel)) (Block.ok.part holds16_56 0 2416 (by decide +kernel)))

theorem holds15_46 : Block.ok 20 data15_46 :=
  Block.pass (b := (Block.add (Block.part data16_54 994 3010) (Block.part data16_55 0 1746))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_54 994 3010 (by decide +kernel)) (Block.ok.part holds16_55 0 1746 (by decide +kernel)))

theorem holds15_45 : Block.ok 20 data15_45 :=
  Block.pass (b := (Block.add (Block.part data16_53 347 3657) (Block.part data16_54 0 994))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_53 347 3657 (by decide +kernel)) (Block.ok.part holds16_54 0 994 (by decide +kernel)))

theorem holds15_44 : Block.ok 20 data15_44 :=
  Block.pass (b := (Block.add (Block.part data16_51 3647 357) (Block.add data16_52 (Block.part data16_53 0 347)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_51 3647 357 (by decide +kernel)) (Block.ok.add holds16_52 (Block.ok.part holds16_53 0 347 (by decide +kernel))))
