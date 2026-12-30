module

public import PeakReview.Proofs.Edge16S111.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,828 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_38 3533 441) (Block.part data20_39 0 3765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 3533 441 (by decide +kernel)) (Block.ok.part holds20_39 0 3765 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_37 3497 476) (Block.part data20_38 0 3533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 3497 476 (by decide +kernel)) (Block.ok.part holds20_38 0 3533 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_36 3497 477) (Block.part data20_37 0 3497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 3497 477 (by decide +kernel)) (Block.ok.part holds20_37 0 3497 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_35 3399 574) (Block.part data20_36 0 3497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 3399 574 (by decide +kernel)) (Block.ok.part holds20_36 0 3497 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_34 3340 634) (Block.part data20_35 0 3399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 3340 634 (by decide +kernel)) (Block.ok.part holds20_35 0 3399 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_33 3199 774) (Block.part data20_34 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 3199 774 (by decide +kernel)) (Block.ok.part holds20_34 0 3340 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_32 2934 1040) (Block.part data20_33 0 3199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 2934 1040 (by decide +kernel)) (Block.ok.part holds20_33 0 3199 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_31 2540 1433) (Block.part data20_32 0 2934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 2540 1433 (by decide +kernel)) (Block.ok.part holds20_32 0 2934 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_30 2117 1857) (Block.part data20_31 0 2540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 2117 1857 (by decide +kernel)) (Block.ok.part holds20_31 0 2540 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_29 1542 2431) (Block.part data20_30 0 2117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 1542 2431 (by decide +kernel)) (Block.ok.part holds20_30 0 2117 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_28 1062 2912) (Block.part data20_29 0 1542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 1062 2912 (by decide +kernel)) (Block.ok.part holds20_29 0 1542 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_27 706 3267) (Block.part data20_28 0 1062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 706 3267 (by decide +kernel)) (Block.ok.part holds20_28 0 1062 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_26 328 3646) (Block.part data20_27 0 706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 328 3646 (by decide +kernel)) (Block.ok.part holds20_27 0 706 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_24 3927 47) (Block.add data20_25 (Block.part data20_26 0 328)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 3927 47 (by decide +kernel)) (Block.ok.add holds20_25 (Block.ok.part holds20_26 0 328 (by decide +kernel))))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_23 3446 527) (Block.part data20_24 0 3927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3446 527 (by decide +kernel)) (Block.ok.part holds20_24 0 3927 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_22 2872 1102) (Block.part data20_23 0 3446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 2872 1102 (by decide +kernel)) (Block.ok.part holds20_23 0 3446 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_21 2133 1840) (Block.part data20_22 0 2872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 2133 1840 (by decide +kernel)) (Block.ok.part holds20_22 0 2872 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_20 1283 2691) (Block.part data20_21 0 2133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 1283 2691 (by decide +kernel)) (Block.ok.part holds20_21 0 2133 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_19 602 3371) (Block.part data20_20 0 1283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 602 3371 (by decide +kernel)) (Block.ok.part holds20_20 0 1283 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_18 90 3884) (Block.part data20_19 0 602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 90 3884 (by decide +kernel)) (Block.ok.part holds20_19 0 602 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_16 3559 415) (Block.add data20_17 (Block.part data20_18 0 90)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3559 415 (by decide +kernel)) (Block.ok.add holds20_17 (Block.ok.part holds20_18 0 90 (by decide +kernel))))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_15 2947 1026) (Block.part data20_16 0 3559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2947 1026 (by decide +kernel)) (Block.ok.part holds20_16 0 3559 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_14 1969 2005) (Block.part data20_15 0 2947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1969 2005 (by decide +kernel)) (Block.ok.part holds20_15 0 2947 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_13 1230 2743) (Block.part data20_14 0 1969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1230 2743 (by decide +kernel)) (Block.ok.part holds20_14 0 1969 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_12 1005 2969) (Block.part data20_13 0 1230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1005 2969 (by decide +kernel)) (Block.ok.part holds20_13 0 1230 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_11 504 3469) (Block.part data20_12 0 1005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 504 3469 (by decide +kernel)) (Block.ok.part holds20_12 0 1005 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_9 3791 182) (Block.add data20_10 (Block.part data20_11 0 504)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3791 182 (by decide +kernel)) (Block.ok.add holds20_10 (Block.ok.part holds20_11 0 504 (by decide +kernel))))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_8 2900 1074) (Block.part data20_9 0 3791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2900 1074 (by decide +kernel)) (Block.ok.part holds20_9 0 3791 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_7 1988 1985) (Block.part data20_8 0 2900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1988 1985 (by decide +kernel)) (Block.ok.part holds20_8 0 2900 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_6 886 3088) (Block.part data20_7 0 1988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 886 3088 (by decide +kernel)) (Block.ok.part holds20_7 0 1988 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 3906 68) (Block.add data20_5 (Block.part data20_6 0 886)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3906 68 (by decide +kernel)) (Block.ok.add holds20_5 (Block.ok.part holds20_6 0 886 (by decide +kernel))))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 2977 996) (Block.part data20_4 0 3906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2977 996 (by decide +kernel)) (Block.ok.part holds20_4 0 3906 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 2171 1803) (Block.part data20_3 0 2977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2171 1803 (by decide +kernel)) (Block.ok.part holds20_3 0 2977 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 1096 2877) (Block.part data20_2 0 2171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1096 2877 (by decide +kernel)) (Block.ok.part holds20_2 0 2171 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 1096 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_49 3971 50) data19_50)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 3971 50 (by decide +kernel)) holds19_50)

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_48 3772 248) (Block.part data19_49 0 3971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 3772 248 (by decide +kernel)) (Block.ok.part holds19_49 0 3971 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_47 3427 594) (Block.part data19_48 0 3772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 3427 594 (by decide +kernel)) (Block.ok.part holds19_48 0 3772 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_46 2903 1117) (Block.part data19_47 0 3427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 2903 1117 (by decide +kernel)) (Block.ok.part holds19_47 0 3427 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_45 2372 1649) (Block.part data19_46 0 2903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 2372 1649 (by decide +kernel)) (Block.ok.part holds19_46 0 2903 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_44 1895 2126) (Block.part data19_45 0 2372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 1895 2126 (by decide +kernel)) (Block.ok.part holds19_45 0 2372 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_43 1244 2776) (Block.part data19_44 0 1895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 1244 2776 (by decide +kernel)) (Block.ok.part holds19_44 0 1895 (by decide +kernel)))
