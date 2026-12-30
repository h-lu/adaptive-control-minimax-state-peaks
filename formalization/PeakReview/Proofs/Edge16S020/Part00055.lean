module

public import PeakReview.Proofs.Edge16S020.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,068 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_14 3261 722) (Block.part data20_15 0 3676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3261 722 (by decide +kernel)) (Block.ok.part holds20_15 0 3676 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_13 2886 1098) (Block.part data20_14 0 3261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2886 1098 (by decide +kernel)) (Block.ok.part holds20_14 0 3261 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 2499 1484) (Block.part data20_13 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2499 1484 (by decide +kernel)) (Block.ok.part holds20_13 0 2886 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 1995 1988) (Block.part data20_12 0 2499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1995 1988 (by decide +kernel)) (Block.ok.part holds20_12 0 2499 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 1760 2224) (Block.part data20_11 0 1995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1760 2224 (by decide +kernel)) (Block.ok.part holds20_11 0 1995 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 1534 2449) (Block.part data20_10 0 1760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1534 2449 (by decide +kernel)) (Block.ok.part holds20_10 0 1760 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 1309 2675) (Block.part data20_9 0 1534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1309 2675 (by decide +kernel)) (Block.ok.part holds20_9 0 1534 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 978 3005) (Block.part data20_8 0 1309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 978 3005 (by decide +kernel)) (Block.ok.part holds20_8 0 1309 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 913 3070) (Block.part data20_7 0 978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 913 3070 (by decide +kernel)) (Block.ok.part holds20_7 0 978 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 800 3184) (Block.part data20_6 0 913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 800 3184 (by decide +kernel)) (Block.ok.part holds20_6 0 913 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 717 3266) (Block.part data20_5 0 800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 717 3266 (by decide +kernel)) (Block.ok.part holds20_5 0 800 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 506 3477) (Block.part data20_4 0 717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 506 3477 (by decide +kernel)) (Block.ok.part holds20_4 0 717 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 395 3589) (Block.part data20_3 0 506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 395 3589 (by decide +kernel)) (Block.ok.part holds20_3 0 506 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 200 3783) (Block.part data20_2 0 395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 200 3783 (by decide +kernel)) (Block.ok.part holds20_2 0 395 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 200 (by decide +kernel)))

theorem holds18_57 : Block.ok 16 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_71 3305 678) data19_72)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_71 3305 678 (by decide +kernel)) holds19_72)

theorem holds18_56 : Block.ok 16 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_70 2424 1558) (Block.part data19_71 0 3305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_70 2424 1558 (by decide +kernel)) (Block.ok.part holds19_71 0 3305 (by decide +kernel)))

theorem holds18_55 : Block.ok 16 data18_55 :=
  Block.pass (b := (Block.add (Block.part data19_69 1579 2404) (Block.part data19_70 0 2424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_69 1579 2404 (by decide +kernel)) (Block.ok.part holds19_70 0 2424 (by decide +kernel)))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_68 683 3300) (Block.part data19_69 0 1579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_68 683 3300 (by decide +kernel)) (Block.ok.part holds19_69 0 1579 (by decide +kernel)))

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_66 3637 346) (Block.add data19_67 (Block.part data19_68 0 683)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_66 3637 346 (by decide +kernel)) (Block.ok.add holds19_67 (Block.ok.part holds19_68 0 683 (by decide +kernel))))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_65 2656 1327) (Block.part data19_66 0 3637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_65 2656 1327 (by decide +kernel)) (Block.ok.part holds19_66 0 3637 (by decide +kernel)))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_64 1695 2287) (Block.part data19_65 0 2656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_64 1695 2287 (by decide +kernel)) (Block.ok.part holds19_65 0 2656 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_63 702 3281) (Block.part data19_64 0 1695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_63 702 3281 (by decide +kernel)) (Block.ok.part holds19_64 0 1695 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_61 3695 287) (Block.add data19_62 (Block.part data19_63 0 702)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_61 3695 287 (by decide +kernel)) (Block.ok.add holds19_62 (Block.ok.part holds19_63 0 702 (by decide +kernel))))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_60 2780 1203) (Block.part data19_61 0 3695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 2780 1203 (by decide +kernel)) (Block.ok.part holds19_61 0 3695 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_59 1713 2270) (Block.part data19_60 0 2780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 1713 2270 (by decide +kernel)) (Block.ok.part holds19_60 0 2780 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_58 553 3429) (Block.part data19_59 0 1713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 553 3429 (by decide +kernel)) (Block.ok.part holds19_59 0 1713 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_56 3281 702) (Block.add data19_57 (Block.part data19_58 0 553)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 3281 702 (by decide +kernel)) (Block.ok.add holds19_57 (Block.ok.part holds19_58 0 553 (by decide +kernel))))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_55 2168 1814) (Block.part data19_56 0 3281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 2168 1814 (by decide +kernel)) (Block.ok.part holds19_56 0 3281 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_54 1086 2897) (Block.part data19_55 0 2168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 1086 2897 (by decide +kernel)) (Block.ok.part holds19_55 0 2168 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_53 2 3981) (Block.part data19_54 0 1086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 2 3981 (by decide +kernel)) (Block.ok.part holds19_54 0 1086 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_51 2964 1019) (Block.add data19_52 (Block.part data19_53 0 2)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 2964 1019 (by decide +kernel)) (Block.ok.add holds19_52 (Block.ok.part holds19_53 0 2 (by decide +kernel))))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_50 1970 2013) (Block.part data19_51 0 2964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 1970 2013 (by decide +kernel)) (Block.ok.part holds19_51 0 2964 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_49 810 3172) (Block.part data19_50 0 1970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 810 3172 (by decide +kernel)) (Block.ok.part holds19_50 0 1970 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_47 3533 450) (Block.add data19_48 (Block.part data19_49 0 810)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 3533 450 (by decide +kernel)) (Block.ok.add holds19_48 (Block.ok.part holds19_49 0 810 (by decide +kernel))))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_46 2392 1590) (Block.part data19_47 0 3533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 2392 1590 (by decide +kernel)) (Block.ok.part holds19_47 0 3533 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_45 1229 2754) (Block.part data19_46 0 2392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 1229 2754 (by decide +kernel)) (Block.ok.part holds19_46 0 2392 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_43 3968 14) (Block.add data19_44 (Block.part data19_45 0 1229)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 3968 14 (by decide +kernel)) (Block.ok.add holds19_44 (Block.ok.part holds19_45 0 1229 (by decide +kernel))))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_42 2730 1253) (Block.part data19_43 0 3968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 2730 1253 (by decide +kernel)) (Block.ok.part holds19_43 0 3968 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_41 1434 2549) (Block.part data19_42 0 2730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 1434 2549 (by decide +kernel)) (Block.ok.part holds19_42 0 2730 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_40 285 3697) (Block.part data19_41 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 285 3697 (by decide +kernel)) (Block.ok.part holds19_41 0 1434 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_38 3261 722) (Block.add data19_39 (Block.part data19_40 0 285)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 3261 722 (by decide +kernel)) (Block.ok.add holds19_39 (Block.ok.part holds19_40 0 285 (by decide +kernel))))
