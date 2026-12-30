module

public import PeakReview.Proofs.Edge16S023.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,214 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_24 3436 551) (Block.part data20_25 0 3748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 3436 551 (by decide +kernel)) (Block.ok.part holds20_25 0 3748 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_23 3192 795) (Block.part data20_24 0 3436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3192 795 (by decide +kernel)) (Block.ok.part holds20_24 0 3436 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_22 2719 1268) (Block.part data20_23 0 3192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 2719 1268 (by decide +kernel)) (Block.ok.part holds20_23 0 3192 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_21 2349 1638) (Block.part data20_22 0 2719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 2349 1638 (by decide +kernel)) (Block.ok.part holds20_22 0 2719 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_20 1817 2170) (Block.part data20_21 0 2349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 1817 2170 (by decide +kernel)) (Block.ok.part holds20_21 0 2349 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_19 1542 2446) (Block.part data20_20 0 1817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 1542 2446 (by decide +kernel)) (Block.ok.part holds20_20 0 1817 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_18 1222 2765) (Block.part data20_19 0 1542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 1222 2765 (by decide +kernel)) (Block.ok.part holds20_19 0 1542 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_17 947 3040) (Block.part data20_18 0 1222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 947 3040 (by decide +kernel)) (Block.ok.part holds20_18 0 1222 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_16 507 3480) (Block.part data20_17 0 947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 507 3480 (by decide +kernel)) (Block.ok.part holds20_17 0 947 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_15 232 3755) (Block.part data20_16 0 507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 232 3755 (by decide +kernel)) (Block.ok.part holds20_16 0 507 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_13 3933 54) (Block.add data20_14 (Block.part data20_15 0 232)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 3933 54 (by decide +kernel)) (Block.ok.add holds20_14 (Block.ok.part holds20_15 0 232 (by decide +kernel))))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 3779 209) (Block.part data20_13 0 3933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3779 209 (by decide +kernel)) (Block.ok.part holds20_13 0 3933 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 3542 445) (Block.part data20_12 0 3779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3542 445 (by decide +kernel)) (Block.ok.part holds20_12 0 3779 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 3142 845) (Block.part data20_11 0 3542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3142 845 (by decide +kernel)) (Block.ok.part holds20_11 0 3542 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 2738 1249) (Block.part data20_10 0 3142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2738 1249 (by decide +kernel)) (Block.ok.part holds20_10 0 3142 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 2353 1634) (Block.part data20_9 0 2738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2353 1634 (by decide +kernel)) (Block.ok.part holds20_9 0 2738 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 2027 1960) (Block.part data20_8 0 2353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2027 1960 (by decide +kernel)) (Block.ok.part holds20_8 0 2353 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 1539 2449) (Block.part data20_7 0 2027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1539 2449 (by decide +kernel)) (Block.ok.part holds20_7 0 2027 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1358 2629) (Block.part data20_6 0 1539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1358 2629 (by decide +kernel)) (Block.ok.part holds20_6 0 1539 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 1205 2782) (Block.part data20_5 0 1358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1205 2782 (by decide +kernel)) (Block.ok.part holds20_5 0 1358 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 916 3071) (Block.part data20_4 0 1205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 916 3071 (by decide +kernel)) (Block.ok.part holds20_4 0 1205 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 534 3453) (Block.part data20_3 0 916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 534 3453 (by decide +kernel)) (Block.ok.part holds20_3 0 916 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 224 3763) (Block.part data20_2 0 534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 224 3763 (by decide +kernel)) (Block.ok.part holds20_2 0 534 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 224 (by decide +kernel)))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_67 2610 1396) data19_68)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_67 2610 1396 (by decide +kernel)) holds19_68)

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_66 1156 2850) (Block.part data19_67 0 2610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_66 1156 2850 (by decide +kernel)) (Block.ok.part holds19_67 0 2610 (by decide +kernel)))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_64 3801 205) (Block.add data19_65 (Block.part data19_66 0 1156)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_64 3801 205 (by decide +kernel)) (Block.ok.add holds19_65 (Block.ok.part holds19_66 0 1156 (by decide +kernel))))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_63 2394 1612) (Block.part data19_64 0 3801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_63 2394 1612 (by decide +kernel)) (Block.ok.part holds19_64 0 3801 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_62 1102 2905) (Block.part data19_63 0 2394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_62 1102 2905 (by decide +kernel)) (Block.ok.part holds19_63 0 2394 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_60 3743 263) (Block.add data19_61 (Block.part data19_62 0 1102)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 3743 263 (by decide +kernel)) (Block.ok.add holds19_61 (Block.ok.part holds19_62 0 1102 (by decide +kernel))))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_59 2225 1781) (Block.part data19_60 0 3743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 2225 1781 (by decide +kernel)) (Block.ok.part holds19_60 0 3743 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_58 855 3152) (Block.part data19_59 0 2225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 855 3152 (by decide +kernel)) (Block.ok.part holds19_59 0 2225 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_56 3637 369) (Block.add data19_57 (Block.part data19_58 0 855)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 3637 369 (by decide +kernel)) (Block.ok.add holds19_57 (Block.ok.part holds19_58 0 855 (by decide +kernel))))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_55 2348 1659) (Block.part data19_56 0 3637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 2348 1659 (by decide +kernel)) (Block.ok.part holds19_56 0 3637 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_54 1062 2944) (Block.part data19_55 0 2348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 1062 2944 (by decide +kernel)) (Block.ok.part holds19_55 0 2348 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_52 3878 128) (Block.add data19_53 (Block.part data19_54 0 1062)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 3878 128 (by decide +kernel)) (Block.ok.add holds19_53 (Block.ok.part holds19_54 0 1062 (by decide +kernel))))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_51 2567 1440) (Block.part data19_52 0 3878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 2567 1440 (by decide +kernel)) (Block.ok.part holds19_52 0 3878 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_50 1329 2677) (Block.part data19_51 0 2567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 1329 2677 (by decide +kernel)) (Block.ok.part holds19_51 0 2567 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_49 39 3967) (Block.part data19_50 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 39 3967 (by decide +kernel)) (Block.ok.part holds19_50 0 1329 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_47 2782 1224) (Block.add data19_48 (Block.part data19_49 0 39)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 2782 1224 (by decide +kernel)) (Block.ok.add holds19_48 (Block.ok.part holds19_49 0 39 (by decide +kernel))))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_46 1535 2471) (Block.part data19_47 0 2782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 1535 2471 (by decide +kernel)) (Block.ok.part holds19_47 0 2782 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_45 342 3664) (Block.part data19_46 0 1535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 342 3664 (by decide +kernel)) (Block.ok.part holds19_46 0 1535 (by decide +kernel)))
