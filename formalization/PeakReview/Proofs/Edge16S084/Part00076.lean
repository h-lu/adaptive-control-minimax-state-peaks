module

public import PeakReview.Proofs.Edge16S084.Part00069

/-! Terminal root 16. The kernel checks every transition on 168,879 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_53 1629 2374) (Block.part data18_54 0 3014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 1629 2374 (by decide +kernel)) (Block.ok.part holds18_54 0 3014 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_52 324 3680) (Block.part data18_53 0 1629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 324 3680 (by decide +kernel)) (Block.ok.part holds18_53 0 1629 (by decide +kernel)))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_50 2759 1244) (Block.add data18_51 (Block.part data18_52 0 324)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 2759 1244 (by decide +kernel)) (Block.ok.add holds18_51 (Block.ok.part holds18_52 0 324 (by decide +kernel))))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_49 1734 2269) (Block.part data18_50 0 2759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 1734 2269 (by decide +kernel)) (Block.ok.part holds18_50 0 2759 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_48 505 3499) (Block.part data18_49 0 1734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 505 3499 (by decide +kernel)) (Block.ok.part holds18_49 0 1734 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_46 3224 779) (Block.add data18_47 (Block.part data18_48 0 505)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 3224 779 (by decide +kernel)) (Block.ok.add holds18_47 (Block.ok.part holds18_48 0 505 (by decide +kernel))))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_45 1967 2037) (Block.part data18_46 0 3224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 1967 2037 (by decide +kernel)) (Block.ok.part holds18_46 0 3224 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_44 623 3380) (Block.part data18_45 0 1967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 623 3380 (by decide +kernel)) (Block.ok.part holds18_45 0 1967 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_42 3210 793) (Block.add data18_43 (Block.part data18_44 0 623)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 3210 793 (by decide +kernel)) (Block.ok.add holds18_43 (Block.ok.part holds18_44 0 623 (by decide +kernel))))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_41 1720 2284) (Block.part data18_42 0 3210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 1720 2284 (by decide +kernel)) (Block.ok.part holds18_42 0 3210 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_40 300 3703) (Block.part data18_41 0 1720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 300 3703 (by decide +kernel)) (Block.ok.part holds18_41 0 1720 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_38 2897 1106) (Block.add data18_39 (Block.part data18_40 0 300)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 2897 1106 (by decide +kernel)) (Block.ok.add holds18_39 (Block.ok.part holds18_40 0 300 (by decide +kernel))))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_37 1452 2552) (Block.part data18_38 0 2897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 1452 2552 (by decide +kernel)) (Block.ok.part holds18_38 0 2897 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_35 3989 14) (Block.add data18_36 (Block.part data18_37 0 1452)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 3989 14 (by decide +kernel)) (Block.ok.add holds18_36 (Block.ok.part holds18_37 0 1452 (by decide +kernel))))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_34 2658 1345) (Block.part data18_35 0 3989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 2658 1345 (by decide +kernel)) (Block.ok.part holds18_35 0 3989 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_33 1361 2643) (Block.part data18_34 0 2658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 1361 2643 (by decide +kernel)) (Block.ok.part holds18_34 0 2658 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_32 88 3915) (Block.part data18_33 0 1361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 88 3915 (by decide +kernel)) (Block.ok.part holds18_33 0 1361 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_30 2757 1247) (Block.add data18_31 (Block.part data18_32 0 88)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2757 1247 (by decide +kernel)) (Block.ok.add holds18_31 (Block.ok.part holds18_32 0 88 (by decide +kernel))))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_29 1491 2512) (Block.part data18_30 0 2757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1491 2512 (by decide +kernel)) (Block.ok.part holds18_30 0 2757 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_28 138 3865) (Block.part data18_29 0 1491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 138 3865 (by decide +kernel)) (Block.ok.part holds18_29 0 1491 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_26 2748 1256) (Block.add data18_27 (Block.part data18_28 0 138)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2748 1256 (by decide +kernel)) (Block.ok.add holds18_27 (Block.ok.part holds18_28 0 138 (by decide +kernel))))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_25 1309 2694) (Block.part data18_26 0 2748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1309 2694 (by decide +kernel)) (Block.ok.part holds18_26 0 2748 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_23 3885 118) (Block.add data18_24 (Block.part data18_25 0 1309)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3885 118 (by decide +kernel)) (Block.ok.add holds18_24 (Block.ok.part holds18_25 0 1309 (by decide +kernel))))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_22 2567 1437) (Block.part data18_23 0 3885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2567 1437 (by decide +kernel)) (Block.ok.part holds18_23 0 3885 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_21 1254 2749) (Block.part data18_22 0 2567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1254 2749 (by decide +kernel)) (Block.ok.part holds18_22 0 2567 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_19 3959 44) (Block.add data18_20 (Block.part data18_21 0 1254)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3959 44 (by decide +kernel)) (Block.ok.add holds18_20 (Block.ok.part holds18_21 0 1254 (by decide +kernel))))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_18 2632 1372) (Block.part data18_19 0 3959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2632 1372 (by decide +kernel)) (Block.ok.part holds18_19 0 3959 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_17 1189 2814) (Block.part data18_18 0 2632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1189 2814 (by decide +kernel)) (Block.ok.part holds18_18 0 2632 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 3755 249) (Block.add data18_16 (Block.part data18_17 0 1189)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3755 249 (by decide +kernel)) (Block.ok.add holds18_16 (Block.ok.part holds18_17 0 1189 (by decide +kernel))))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_14 2356 1647) (Block.part data18_15 0 3755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2356 1647 (by decide +kernel)) (Block.ok.part holds18_15 0 3755 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_13 896 3107) (Block.part data18_14 0 2356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 896 3107 (by decide +kernel)) (Block.ok.part holds18_14 0 2356 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 3614 390) (Block.add data18_12 (Block.part data18_13 0 896)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3614 390 (by decide +kernel)) (Block.ok.add holds18_12 (Block.ok.part holds18_13 0 896 (by decide +kernel))))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 2397 1606) (Block.part data18_11 0 3614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2397 1606 (by decide +kernel)) (Block.ok.part holds18_11 0 3614 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_9 1212 2791) (Block.part data18_10 0 2397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 1212 2791 (by decide +kernel)) (Block.ok.part holds18_10 0 2397 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_8 101 3902) (Block.part data18_9 0 1212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 101 3902 (by decide +kernel)) (Block.ok.part holds18_9 0 1212 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 2849 1154) (Block.add data18_7 (Block.part data18_8 0 101)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 2849 1154 (by decide +kernel)) (Block.ok.add holds18_7 (Block.ok.part holds18_8 0 101 (by decide +kernel))))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 1491 2512) (Block.part data18_6 0 2849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1491 2512 (by decide +kernel)) (Block.ok.part holds18_6 0 2849 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_4 4 3999) (Block.part data18_5 0 1491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 4 3999 (by decide +kernel)) (Block.ok.part holds18_5 0 1491 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2750 1253) (Block.add data18_3 (Block.part data18_4 0 4)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2750 1253 (by decide +kernel)) (Block.ok.add holds18_3 (Block.ok.part holds18_4 0 4 (by decide +kernel))))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1410 2593) (Block.part data18_2 0 2750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1410 2593 (by decide +kernel)) (Block.ok.part holds18_2 0 2750 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1410 (by decide +kernel)))

theorem holds16_43 : Block.ok 16 data16_43 :=
  Block.pass (b := (Block.add (Block.part data17_57 2449 1573) data17_58)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_57 2449 1573 (by decide +kernel)) holds17_58)
