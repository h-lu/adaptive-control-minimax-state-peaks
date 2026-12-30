module

public import PeakReview.Proofs.Edge16S084.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,137 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_65 : Block.ok 16 data18_65 :=
  Block.pass (b := (Block.add (Block.part data19_81 904 3107) (Block.part data19_82 0 2019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_81 904 3107 (by decide +kernel)) (Block.ok.part holds19_82 0 2019 (by decide +kernel)))

theorem holds18_64 : Block.ok 16 data18_64 :=
  Block.pass (b := (Block.add (Block.part data19_79 3718 293) (Block.add data19_80 (Block.part data19_81 0 904)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_79 3718 293 (by decide +kernel)) (Block.ok.add holds19_80 (Block.ok.part holds19_81 0 904 (by decide +kernel))))

theorem holds18_63 : Block.ok 16 data18_63 :=
  Block.pass (b := (Block.add (Block.part data19_78 2652 1359) (Block.part data19_79 0 3718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_78 2652 1359 (by decide +kernel)) (Block.ok.part holds19_79 0 3718 (by decide +kernel)))

theorem holds18_62 : Block.ok 16 data18_62 :=
  Block.pass (b := (Block.add (Block.part data19_77 1424 2587) (Block.part data19_78 0 2652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_77 1424 2587 (by decide +kernel)) (Block.ok.part holds19_78 0 2652 (by decide +kernel)))

theorem holds18_61 : Block.ok 16 data18_61 :=
  Block.pass (b := (Block.add (Block.part data19_76 203 3807) (Block.part data19_77 0 1424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_76 203 3807 (by decide +kernel)) (Block.ok.part holds19_77 0 1424 (by decide +kernel)))

theorem holds18_60 : Block.ok 16 data18_60 :=
  Block.pass (b := (Block.add (Block.part data19_74 2913 1098) (Block.add data19_75 (Block.part data19_76 0 203)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_74 2913 1098 (by decide +kernel)) (Block.ok.add holds19_75 (Block.ok.part holds19_76 0 203 (by decide +kernel))))

theorem holds18_59 : Block.ok 16 data18_59 :=
  Block.pass (b := (Block.add (Block.part data19_73 1760 2251) (Block.part data19_74 0 2913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_73 1760 2251 (by decide +kernel)) (Block.ok.part holds19_74 0 2913 (by decide +kernel)))

theorem holds18_58 : Block.ok 16 data18_58 :=
  Block.pass (b := (Block.add (Block.part data19_72 627 3384) (Block.part data19_73 0 1760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_72 627 3384 (by decide +kernel)) (Block.ok.part holds19_73 0 1760 (by decide +kernel)))

theorem holds18_57 : Block.ok 16 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_70 3472 539) (Block.add data19_71 (Block.part data19_72 0 627)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_70 3472 539 (by decide +kernel)) (Block.ok.add holds19_71 (Block.ok.part holds19_72 0 627 (by decide +kernel))))

theorem holds18_56 : Block.ok 16 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_69 2207 1804) (Block.part data19_70 0 3472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_69 2207 1804 (by decide +kernel)) (Block.ok.part holds19_70 0 3472 (by decide +kernel)))

theorem holds18_55 : Block.ok 16 data18_55 :=
  Block.pass (b := (Block.add (Block.part data19_68 1082 2928) (Block.part data19_69 0 2207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_68 1082 2928 (by decide +kernel)) (Block.ok.part holds19_69 0 2207 (by decide +kernel)))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_66 3952 59) (Block.add data19_67 (Block.part data19_68 0 1082)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_66 3952 59 (by decide +kernel)) (Block.ok.add holds19_67 (Block.ok.part holds19_68 0 1082 (by decide +kernel))))

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_65 2841 1170) (Block.part data19_66 0 3952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_65 2841 1170 (by decide +kernel)) (Block.ok.part holds19_66 0 3952 (by decide +kernel)))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_64 1811 2200) (Block.part data19_65 0 2841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_64 1811 2200 (by decide +kernel)) (Block.ok.part holds19_65 0 2841 (by decide +kernel)))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_63 775 3236) (Block.part data19_64 0 1811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_63 775 3236 (by decide +kernel)) (Block.ok.part holds19_64 0 1811 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_61 3819 192) (Block.add data19_62 (Block.part data19_63 0 775)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_61 3819 192 (by decide +kernel)) (Block.ok.add holds19_62 (Block.ok.part holds19_63 0 775 (by decide +kernel))))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_60 2879 1131) (Block.part data19_61 0 3819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 2879 1131 (by decide +kernel)) (Block.ok.part holds19_61 0 3819 (by decide +kernel)))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_59 1984 2027) (Block.part data19_60 0 2879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 1984 2027 (by decide +kernel)) (Block.ok.part holds19_60 0 2879 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_58 1030 2981) (Block.part data19_59 0 1984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 1030 2981 (by decide +kernel)) (Block.ok.part holds19_59 0 1984 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_57 141 3870) (Block.part data19_58 0 1030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 141 3870 (by decide +kernel)) (Block.ok.part holds19_58 0 1030 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_55 3114 897) (Block.add data19_56 (Block.part data19_57 0 141)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 3114 897 (by decide +kernel)) (Block.ok.add holds19_56 (Block.ok.part holds19_57 0 141 (by decide +kernel))))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_54 1949 2062) (Block.part data19_55 0 3114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 1949 2062 (by decide +kernel)) (Block.ok.part holds19_55 0 3114 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_53 890 3120) (Block.part data19_54 0 1949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 890 3120 (by decide +kernel)) (Block.ok.part holds19_54 0 1949 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_51 3920 91) (Block.add data19_52 (Block.part data19_53 0 890)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 3920 91 (by decide +kernel)) (Block.ok.add holds19_52 (Block.ok.part holds19_53 0 890 (by decide +kernel))))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_50 2886 1125) (Block.part data19_51 0 3920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 2886 1125 (by decide +kernel)) (Block.ok.part holds19_51 0 3920 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_49 1716 2295) (Block.part data19_50 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 1716 2295 (by decide +kernel)) (Block.ok.part holds19_50 0 2886 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_48 649 3362) (Block.part data19_49 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 649 3362 (by decide +kernel)) (Block.ok.part holds19_49 0 1716 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_46 3550 461) (Block.add data19_47 (Block.part data19_48 0 649)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 3550 461 (by decide +kernel)) (Block.ok.add holds19_47 (Block.ok.part holds19_48 0 649 (by decide +kernel))))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_45 2439 1571) (Block.part data19_46 0 3550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 2439 1571 (by decide +kernel)) (Block.ok.part holds19_46 0 3550 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_44 1342 2669) (Block.part data19_45 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 1342 2669 (by decide +kernel)) (Block.ok.part holds19_45 0 2439 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_43 446 3565) (Block.part data19_44 0 1342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 446 3565 (by decide +kernel)) (Block.ok.part holds19_44 0 1342 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_41 3511 500) (Block.add data19_42 (Block.part data19_43 0 446)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 3511 500 (by decide +kernel)) (Block.ok.add holds19_42 (Block.ok.part holds19_43 0 446 (by decide +kernel))))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_40 2495 1516) (Block.part data19_41 0 3511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 2495 1516 (by decide +kernel)) (Block.ok.part holds19_41 0 3511 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_39 1675 2336) (Block.part data19_40 0 2495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 1675 2336 (by decide +kernel)) (Block.ok.part holds19_40 0 2495 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_38 761 3249) (Block.part data19_39 0 1675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 761 3249 (by decide +kernel)) (Block.ok.part holds19_39 0 1675 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_36 3713 298) (Block.add data19_37 (Block.part data19_38 0 761)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 3713 298 (by decide +kernel)) (Block.ok.add holds19_37 (Block.ok.part holds19_38 0 761 (by decide +kernel))))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_35 2636 1375) (Block.part data19_36 0 3713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 2636 1375 (by decide +kernel)) (Block.ok.part holds19_36 0 3713 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_34 1668 2343) (Block.part data19_35 0 2636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 1668 2343 (by decide +kernel)) (Block.ok.part holds19_35 0 2636 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_33 738 3273) (Block.part data19_34 0 1668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 738 3273 (by decide +kernel)) (Block.ok.part holds19_34 0 1668 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_31 3799 212) (Block.add data19_32 (Block.part data19_33 0 738)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3799 212 (by decide +kernel)) (Block.ok.add holds19_32 (Block.ok.part holds19_33 0 738 (by decide +kernel))))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_30 2909 1101) (Block.part data19_31 0 3799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2909 1101 (by decide +kernel)) (Block.ok.part holds19_31 0 3799 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_29 1943 2068) (Block.part data19_30 0 2909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 1943 2068 (by decide +kernel)) (Block.ok.part holds19_30 0 2909 (by decide +kernel)))
