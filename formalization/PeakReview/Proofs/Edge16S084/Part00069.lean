module

public import PeakReview.Proofs.Edge16S084.Part00062

/-! Terminal root 16. The kernel checks every transition on 168,467 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_28 1063 2948) (Block.part data19_29 0 1943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1063 2948 (by decide +kernel)) (Block.ok.part holds19_29 0 1943 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_27 166 3845) (Block.part data19_28 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 166 3845 (by decide +kernel)) (Block.ok.part holds19_28 0 1063 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_25 3272 739) (Block.add data19_26 (Block.part data19_27 0 166)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3272 739 (by decide +kernel)) (Block.ok.add holds19_26 (Block.ok.part holds19_27 0 166 (by decide +kernel))))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_24 2435 1576) (Block.part data19_25 0 3272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2435 1576 (by decide +kernel)) (Block.ok.part holds19_25 0 3272 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_23 1630 2381) (Block.part data19_24 0 2435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1630 2381 (by decide +kernel)) (Block.ok.part holds19_24 0 2435 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_22 719 3291) (Block.part data19_23 0 1630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 719 3291 (by decide +kernel)) (Block.ok.part holds19_23 0 1630 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_20 3786 225) (Block.add data19_21 (Block.part data19_22 0 719)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3786 225 (by decide +kernel)) (Block.ok.add holds19_21 (Block.ok.part holds19_22 0 719 (by decide +kernel))))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_19 2844 1167) (Block.part data19_20 0 3786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2844 1167 (by decide +kernel)) (Block.ok.part holds19_20 0 3786 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_18 1827 2184) (Block.part data19_19 0 2844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1827 2184 (by decide +kernel)) (Block.ok.part holds19_19 0 2844 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_17 814 3197) (Block.part data19_18 0 1827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 814 3197 (by decide +kernel)) (Block.ok.part holds19_18 0 1827 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_15 3828 182) (Block.add data19_16 (Block.part data19_17 0 814)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3828 182 (by decide +kernel)) (Block.ok.add holds19_16 (Block.ok.part holds19_17 0 814 (by decide +kernel))))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_14 2827 1184) (Block.part data19_15 0 3828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2827 1184 (by decide +kernel)) (Block.ok.part holds19_15 0 3828 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_13 2017 1994) (Block.part data19_14 0 2827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2017 1994 (by decide +kernel)) (Block.ok.part holds19_14 0 2827 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_12 1174 2837) (Block.part data19_13 0 2017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1174 2837 (by decide +kernel)) (Block.ok.part holds19_13 0 2017 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_11 150 3861) (Block.part data19_12 0 1174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 150 3861 (by decide +kernel)) (Block.ok.part holds19_12 0 1174 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 3340 671) (Block.add data19_10 (Block.part data19_11 0 150)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3340 671 (by decide +kernel)) (Block.ok.add holds19_10 (Block.ok.part holds19_11 0 150 (by decide +kernel))))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 2255 1756) (Block.part data19_9 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2255 1756 (by decide +kernel)) (Block.ok.part holds19_9 0 3340 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 1391 2619) (Block.part data19_8 0 2255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1391 2619 (by decide +kernel)) (Block.ok.part holds19_8 0 2255 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 407 3604) (Block.part data19_7 0 1391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 407 3604 (by decide +kernel)) (Block.ok.part holds19_7 0 1391 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 3375 636) (Block.add data19_5 (Block.part data19_6 0 407)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3375 636 (by decide +kernel)) (Block.ok.add holds19_5 (Block.ok.part holds19_6 0 407 (by decide +kernel))))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 2409 1602) (Block.part data19_4 0 3375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2409 1602 (by decide +kernel)) (Block.ok.part holds19_4 0 3375 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1594 2417) (Block.part data19_3 0 2409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1594 2417 (by decide +kernel)) (Block.ok.part holds19_3 0 2409 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 782 3229) (Block.part data19_2 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 782 3229 (by decide +kernel)) (Block.ok.part holds19_2 0 1594 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 782 (by decide +kernel)))

theorem holds17_58 : Block.ok 16 data17_58 :=
  Block.pass (b := (Block.add (Block.part data18_77 2759 1244) data18_78)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_77 2759 1244 (by decide +kernel)) holds18_78)

theorem holds17_57 : Block.ok 16 data17_57 :=
  Block.pass (b := (Block.add (Block.part data18_76 1336 2667) (Block.part data18_77 0 2759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_76 1336 2667 (by decide +kernel)) (Block.ok.part holds18_77 0 2759 (by decide +kernel)))

theorem holds17_56 : Block.ok 16 data17_56 :=
  Block.pass (b := (Block.add (Block.part data18_74 3911 92) (Block.add data18_75 (Block.part data18_76 0 1336)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_74 3911 92 (by decide +kernel)) (Block.ok.add holds18_75 (Block.ok.part holds18_76 0 1336 (by decide +kernel))))

theorem holds17_55 : Block.ok 16 data17_55 :=
  Block.pass (b := (Block.add (Block.part data18_73 2517 1486) (Block.part data18_74 0 3911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_73 2517 1486 (by decide +kernel)) (Block.ok.part holds18_74 0 3911 (by decide +kernel)))

theorem holds17_54 : Block.ok 16 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_72 1055 2948) (Block.part data18_73 0 2517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_72 1055 2948 (by decide +kernel)) (Block.ok.part holds18_73 0 2517 (by decide +kernel)))

theorem holds17_53 : Block.ok 16 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_70 3606 397) (Block.add data18_71 (Block.part data18_72 0 1055)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_70 3606 397 (by decide +kernel)) (Block.ok.add holds18_71 (Block.ok.part holds18_72 0 1055 (by decide +kernel))))

theorem holds17_52 : Block.ok 16 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_69 2252 1751) (Block.part data18_70 0 3606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_69 2252 1751 (by decide +kernel)) (Block.ok.part holds18_70 0 3606 (by decide +kernel)))

theorem holds17_51 : Block.ok 16 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_68 855 3148) (Block.part data18_69 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_68 855 3148 (by decide +kernel)) (Block.ok.part holds18_69 0 2252 (by decide +kernel)))

theorem holds17_50 : Block.ok 16 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_66 3529 474) (Block.add data18_67 (Block.part data18_68 0 855)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_66 3529 474 (by decide +kernel)) (Block.ok.add holds18_67 (Block.ok.part holds18_68 0 855 (by decide +kernel))))

theorem holds17_49 : Block.ok 16 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_65 2264 1739) (Block.part data18_66 0 3529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_65 2264 1739 (by decide +kernel)) (Block.ok.part holds18_66 0 3529 (by decide +kernel)))

theorem holds17_48 : Block.ok 16 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_64 1003 3000) (Block.part data18_65 0 2264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_64 1003 3000 (by decide +kernel)) (Block.ok.part holds18_65 0 2264 (by decide +kernel)))

theorem holds17_47 : Block.ok 16 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_62 3558 445) (Block.add data18_63 (Block.part data18_64 0 1003)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_62 3558 445 (by decide +kernel)) (Block.ok.add holds18_63 (Block.ok.part holds18_64 0 1003 (by decide +kernel))))

theorem holds17_46 : Block.ok 16 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_61 2082 1921) (Block.part data18_62 0 3558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_61 2082 1921 (by decide +kernel)) (Block.ok.part holds18_62 0 3558 (by decide +kernel)))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_60 685 3319) (Block.part data18_61 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_60 685 3319 (by decide +kernel)) (Block.ok.part holds18_61 0 2082 (by decide +kernel)))

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_58 3160 843) (Block.add data18_59 (Block.part data18_60 0 685)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_58 3160 843 (by decide +kernel)) (Block.ok.add holds18_59 (Block.ok.part holds18_60 0 685 (by decide +kernel))))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_57 1809 2194) (Block.part data18_58 0 3160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 1809 2194 (by decide +kernel)) (Block.ok.part holds18_58 0 3160 (by decide +kernel)))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_56 430 3574) (Block.part data18_57 0 1809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 430 3574 (by decide +kernel)) (Block.ok.part holds18_57 0 1809 (by decide +kernel)))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_54 3014 989) (Block.add data18_55 (Block.part data18_56 0 430)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 3014 989 (by decide +kernel)) (Block.ok.add holds18_55 (Block.ok.part holds18_56 0 430 (by decide +kernel))))
