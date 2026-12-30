module

public import PeakReview.Proofs.Edge16S086.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,560 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_23 98 3916) (Block.part data19_24 0 850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 98 3916 (by decide +kernel)) (Block.ok.part holds19_24 0 850 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 3352 662) (Block.add data19_22 (Block.part data19_23 0 98)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3352 662 (by decide +kernel)) (Block.ok.add holds19_22 (Block.ok.part holds19_23 0 98 (by decide +kernel))))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_20 2693 1321) (Block.part data19_21 0 3352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2693 1321 (by decide +kernel)) (Block.ok.part holds19_21 0 3352 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_19 2144 1871) (Block.part data19_20 0 2693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2144 1871 (by decide +kernel)) (Block.ok.part holds19_20 0 2693 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_18 1493 2521) (Block.part data19_19 0 2144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1493 2521 (by decide +kernel)) (Block.ok.part holds19_19 0 2144 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_17 832 3182) (Block.part data19_18 0 1493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 832 3182 (by decide +kernel)) (Block.ok.part holds19_18 0 1493 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_16 240 3774) (Block.part data19_17 0 832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 240 3774 (by decide +kernel)) (Block.ok.part holds19_17 0 832 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_14 3565 450) (Block.add data19_15 (Block.part data19_16 0 240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3565 450 (by decide +kernel)) (Block.ok.add holds19_15 (Block.ok.part holds19_16 0 240 (by decide +kernel))))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 3000 1014) (Block.part data19_14 0 3565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3000 1014 (by decide +kernel)) (Block.ok.part holds19_14 0 3565 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 2493 1521) (Block.part data19_13 0 3000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2493 1521 (by decide +kernel)) (Block.ok.part holds19_13 0 3000 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 1863 2151) (Block.part data19_12 0 2493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1863 2151 (by decide +kernel)) (Block.ok.part holds19_12 0 2493 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 1313 2701) (Block.part data19_11 0 1863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1313 2701 (by decide +kernel)) (Block.ok.part holds19_11 0 1863 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 701 3314) (Block.part data19_10 0 1313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 701 3314 (by decide +kernel)) (Block.ok.part holds19_10 0 1313 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 3948 66) (Block.add data19_8 (Block.part data19_9 0 701)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3948 66 (by decide +kernel)) (Block.ok.add holds19_8 (Block.ok.part holds19_9 0 701 (by decide +kernel))))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 3370 644) (Block.part data19_7 0 3948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3370 644 (by decide +kernel)) (Block.ok.part holds19_7 0 3948 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 2755 1259) (Block.part data19_6 0 3370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2755 1259 (by decide +kernel)) (Block.ok.part holds19_6 0 3370 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 2296 1719) (Block.part data19_5 0 2755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2296 1719 (by decide +kernel)) (Block.ok.part holds19_5 0 2755 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1663 2351) (Block.part data19_4 0 2296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1663 2351 (by decide +kernel)) (Block.ok.part holds19_4 0 2296 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1100 2914) (Block.part data19_3 0 1663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1100 2914 (by decide +kernel)) (Block.ok.part holds19_3 0 1663 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 553 3461) (Block.part data19_2 0 1100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 553 3461 (by decide +kernel)) (Block.ok.part holds19_2 0 1100 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 553 (by decide +kernel)))

theorem holds17_53 : Block.ok 16 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_69 2762 1235) data18_70)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_69 2762 1235 (by decide +kernel)) holds18_70)

theorem holds17_52 : Block.ok 16 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_68 1450 2548) (Block.part data18_69 0 2762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_68 1450 2548 (by decide +kernel)) (Block.ok.part holds18_69 0 2762 (by decide +kernel)))

theorem holds17_51 : Block.ok 16 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_67 100 3897) (Block.part data18_68 0 1450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_67 100 3897 (by decide +kernel)) (Block.ok.part holds18_68 0 1450 (by decide +kernel)))

theorem holds17_50 : Block.ok 16 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_65 2760 1237) (Block.add data18_66 (Block.part data18_67 0 100)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_65 2760 1237 (by decide +kernel)) (Block.ok.add holds18_66 (Block.ok.part holds18_67 0 100 (by decide +kernel))))

theorem holds17_49 : Block.ok 16 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_64 1468 2530) (Block.part data18_65 0 2760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_64 1468 2530 (by decide +kernel)) (Block.ok.part holds18_65 0 2760 (by decide +kernel)))

theorem holds17_48 : Block.ok 16 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_63 66 3931) (Block.part data18_64 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_63 66 3931 (by decide +kernel)) (Block.ok.part holds18_64 0 1468 (by decide +kernel)))

theorem holds17_47 : Block.ok 16 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_61 2721 1276) (Block.add data18_62 (Block.part data18_63 0 66)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_61 2721 1276 (by decide +kernel)) (Block.ok.add holds18_62 (Block.ok.part holds18_63 0 66 (by decide +kernel))))

theorem holds17_46 : Block.ok 16 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_60 1242 2756) (Block.part data18_61 0 2721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_60 1242 2756 (by decide +kernel)) (Block.ok.part holds18_61 0 2721 (by decide +kernel)))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_59 48 3949) (Block.part data18_60 0 1242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_59 48 3949 (by decide +kernel)) (Block.ok.part holds18_60 0 1242 (by decide +kernel)))

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_57 2746 1251) (Block.add data18_58 (Block.part data18_59 0 48)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 2746 1251 (by decide +kernel)) (Block.ok.add holds18_58 (Block.ok.part holds18_59 0 48 (by decide +kernel))))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_56 1444 2554) (Block.part data18_57 0 2746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 1444 2554 (by decide +kernel)) (Block.ok.part holds18_57 0 2746 (by decide +kernel)))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_55 216 3781) (Block.part data18_56 0 1444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_55 216 3781 (by decide +kernel)) (Block.ok.part holds18_56 0 1444 (by decide +kernel)))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_53 2890 1107) (Block.add data18_54 (Block.part data18_55 0 216)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 2890 1107 (by decide +kernel)) (Block.ok.add holds18_54 (Block.ok.part holds18_55 0 216 (by decide +kernel))))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_52 1606 2392) (Block.part data18_53 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 1606 2392 (by decide +kernel)) (Block.ok.part holds18_53 0 2890 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_51 351 3646) (Block.part data18_52 0 1606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_51 351 3646 (by decide +kernel)) (Block.ok.part holds18_52 0 1606 (by decide +kernel)))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_49 3025 972) (Block.add data18_50 (Block.part data18_51 0 351)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 3025 972 (by decide +kernel)) (Block.ok.add holds18_50 (Block.ok.part holds18_51 0 351 (by decide +kernel))))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_48 1686 2312) (Block.part data18_49 0 3025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 1686 2312 (by decide +kernel)) (Block.ok.part holds18_49 0 3025 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_47 341 3656) (Block.part data18_48 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 341 3656 (by decide +kernel)) (Block.ok.part holds18_48 0 1686 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_45 2907 1090) (Block.add data18_46 (Block.part data18_47 0 341)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 2907 1090 (by decide +kernel)) (Block.ok.add holds18_46 (Block.ok.part holds18_47 0 341 (by decide +kernel))))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_44 1559 2439) (Block.part data18_45 0 2907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 1559 2439 (by decide +kernel)) (Block.ok.part holds18_45 0 2907 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_43 233 3764) (Block.part data18_44 0 1559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 233 3764 (by decide +kernel)) (Block.ok.part holds18_44 0 1559 (by decide +kernel)))
