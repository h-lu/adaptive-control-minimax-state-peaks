module

public import PeakReview.Proofs.Press8.Part00181

/-! Terminal root 8. The kernel checks every transition on 146,482 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds35_62 : Block.ok 8 data35_62 :=
  Block.pass (b := (Block.add (Block.part data36_71 146 3922) (Block.part data36_72 0 1004))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_71 146 3922 (by decide +kernel)) (Block.ok.part holds36_72 0 1004 (by decide +kernel)))

theorem holds35_61 : Block.ok 8 data35_61 :=
  Block.pass (b := (Block.add (Block.part data36_69 3382 686) (Block.add data36_70 (Block.part data36_71 0 146)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_69 3382 686 (by decide +kernel)) (Block.ok.add holds36_70 (Block.ok.part holds36_71 0 146 (by decide +kernel))))

theorem holds35_60 : Block.ok 8 data35_60 :=
  Block.pass (b := (Block.add (Block.part data36_68 2552 1516) (Block.part data36_69 0 3382))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_68 2552 1516 (by decide +kernel)) (Block.ok.part holds36_69 0 3382 (by decide +kernel)))

theorem holds35_59 : Block.ok 8 data35_59 :=
  Block.pass (b := (Block.add (Block.part data36_67 1691 2378) (Block.part data36_68 0 2552))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_67 1691 2378 (by decide +kernel)) (Block.ok.part holds36_68 0 2552 (by decide +kernel)))

theorem holds35_58 : Block.ok 8 data35_58 :=
  Block.pass (b := (Block.add (Block.part data36_66 871 3197) (Block.part data36_67 0 1691))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_66 871 3197 (by decide +kernel)) (Block.ok.part holds36_67 0 1691 (by decide +kernel)))

theorem holds35_57 : Block.ok 8 data35_57 :=
  Block.pass (b := (Block.add (Block.part data36_65 81 3987) (Block.part data36_66 0 871))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_65 81 3987 (by decide +kernel)) (Block.ok.part holds36_66 0 871 (by decide +kernel)))

theorem holds35_56 : Block.ok 8 data35_56 :=
  Block.pass (b := (Block.add (Block.part data36_63 3582 487) (Block.add data36_64 (Block.part data36_65 0 81)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_63 3582 487 (by decide +kernel)) (Block.ok.add holds36_64 (Block.ok.part holds36_65 0 81 (by decide +kernel))))

theorem holds35_55 : Block.ok 8 data35_55 :=
  Block.pass (b := (Block.add (Block.part data36_62 2939 1129) (Block.part data36_63 0 3582))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_62 2939 1129 (by decide +kernel)) (Block.ok.part holds36_63 0 3582 (by decide +kernel)))

theorem holds35_54 : Block.ok 8 data35_54 :=
  Block.pass (b := (Block.add (Block.part data36_61 2480 1588) (Block.part data36_62 0 2939))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_61 2480 1588 (by decide +kernel)) (Block.ok.part holds36_62 0 2939 (by decide +kernel)))

theorem holds35_53 : Block.ok 8 data35_53 :=
  Block.pass (b := (Block.add (Block.part data36_60 2062 2006) (Block.part data36_61 0 2480))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_60 2062 2006 (by decide +kernel)) (Block.ok.part holds36_61 0 2480 (by decide +kernel)))

theorem holds35_52 : Block.ok 8 data35_52 :=
  Block.pass (b := (Block.add (Block.part data36_59 1592 2477) (Block.part data36_60 0 2062))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_59 1592 2477 (by decide +kernel)) (Block.ok.part holds36_60 0 2062 (by decide +kernel)))

theorem holds35_51 : Block.ok 8 data35_51 :=
  Block.pass (b := (Block.add (Block.part data36_58 1092 2976) (Block.part data36_59 0 1592))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_58 1092 2976 (by decide +kernel)) (Block.ok.part holds36_59 0 1592 (by decide +kernel)))

theorem holds35_50 : Block.ok 8 data35_50 :=
  Block.pass (b := (Block.add (Block.part data36_57 491 3577) (Block.part data36_58 0 1092))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_57 491 3577 (by decide +kernel)) (Block.ok.part holds36_58 0 1092 (by decide +kernel)))

theorem holds35_49 : Block.ok 8 data35_49 :=
  Block.pass (b := (Block.add (Block.part data36_55 3975 94) (Block.add data36_56 (Block.part data36_57 0 491)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_55 3975 94 (by decide +kernel)) (Block.ok.add holds36_56 (Block.ok.part holds36_57 0 491 (by decide +kernel))))

theorem holds35_48 : Block.ok 8 data35_48 :=
  Block.pass (b := (Block.add (Block.part data36_54 3242 826) (Block.part data36_55 0 3975))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_54 3242 826 (by decide +kernel)) (Block.ok.part holds36_55 0 3975 (by decide +kernel)))

theorem holds35_47 : Block.ok 8 data35_47 :=
  Block.pass (b := (Block.add (Block.part data36_53 2694 1374) (Block.part data36_54 0 3242))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_53 2694 1374 (by decide +kernel)) (Block.ok.part holds36_54 0 3242 (by decide +kernel)))

theorem holds35_46 : Block.ok 8 data35_46 :=
  Block.pass (b := (Block.add (Block.part data36_52 2086 1982) (Block.part data36_53 0 2694))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_52 2086 1982 (by decide +kernel)) (Block.ok.part holds36_53 0 2694 (by decide +kernel)))

theorem holds35_45 : Block.ok 8 data35_45 :=
  Block.pass (b := (Block.add (Block.part data36_51 1439 2629) (Block.part data36_52 0 2086))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_51 1439 2629 (by decide +kernel)) (Block.ok.part holds36_52 0 2086 (by decide +kernel)))

theorem holds35_44 : Block.ok 8 data35_44 :=
  Block.pass (b := (Block.add (Block.part data36_50 795 3274) (Block.part data36_51 0 1439))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_50 795 3274 (by decide +kernel)) (Block.ok.part holds36_51 0 1439 (by decide +kernel)))

theorem holds35_43 : Block.ok 8 data35_43 :=
  Block.pass (b := (Block.add (Block.part data36_49 148 3920) (Block.part data36_50 0 795))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_49 148 3920 (by decide +kernel)) (Block.ok.part holds36_50 0 795 (by decide +kernel)))

theorem holds35_42 : Block.ok 8 data35_42 :=
  Block.pass (b := (Block.add (Block.part data36_47 3623 445) (Block.add data36_48 (Block.part data36_49 0 148)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_47 3623 445 (by decide +kernel)) (Block.ok.add holds36_48 (Block.ok.part holds36_49 0 148 (by decide +kernel))))

theorem holds35_41 : Block.ok 8 data35_41 :=
  Block.pass (b := (Block.add (Block.part data36_46 2977 1092) (Block.part data36_47 0 3623))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_46 2977 1092 (by decide +kernel)) (Block.ok.part holds36_47 0 3623 (by decide +kernel)))

theorem holds35_40 : Block.ok 8 data35_40 :=
  Block.pass (b := (Block.add (Block.part data36_45 2188 1880) (Block.part data36_46 0 2977))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_45 2188 1880 (by decide +kernel)) (Block.ok.part holds36_46 0 2977 (by decide +kernel)))

theorem holds35_39 : Block.ok 8 data35_39 :=
  Block.pass (b := (Block.add (Block.part data36_44 1641 2427) (Block.part data36_45 0 2188))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_44 1641 2427 (by decide +kernel)) (Block.ok.part holds36_45 0 2188 (by decide +kernel)))

theorem holds35_38 : Block.ok 8 data35_38 :=
  Block.pass (b := (Block.add (Block.part data36_43 1109 2959) (Block.part data36_44 0 1641))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_43 1109 2959 (by decide +kernel)) (Block.ok.part holds36_44 0 1641 (by decide +kernel)))

theorem holds35_37 : Block.ok 8 data35_37 :=
  Block.pass (b := (Block.add (Block.part data36_42 651 3418) (Block.part data36_43 0 1109))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_42 651 3418 (by decide +kernel)) (Block.ok.part holds36_43 0 1109 (by decide +kernel)))

theorem holds35_36 : Block.ok 8 data35_36 :=
  Block.pass (b := (Block.add (Block.part data36_41 210 3858) (Block.part data36_42 0 651))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_41 210 3858 (by decide +kernel)) (Block.ok.part holds36_42 0 651 (by decide +kernel)))

theorem holds35_35 : Block.ok 8 data35_35 :=
  Block.pass (b := (Block.add (Block.part data36_39 3858 210) (Block.add data36_40 (Block.part data36_41 0 210)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_39 3858 210 (by decide +kernel)) (Block.ok.add holds36_40 (Block.ok.part holds36_41 0 210 (by decide +kernel))))

theorem holds35_34 : Block.ok 8 data35_34 :=
  Block.pass (b := (Block.add (Block.part data36_38 3281 788) (Block.part data36_39 0 3858))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_38 3281 788 (by decide +kernel)) (Block.ok.part holds36_39 0 3858 (by decide +kernel)))

theorem holds35_33 : Block.ok 8 data35_33 :=
  Block.pass (b := (Block.add (Block.part data36_37 2769 1299) (Block.part data36_38 0 3281))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_37 2769 1299 (by decide +kernel)) (Block.ok.part holds36_38 0 3281 (by decide +kernel)))

theorem holds35_32 : Block.ok 8 data35_32 :=
  Block.pass (b := (Block.add (Block.part data36_36 2252 1816) (Block.part data36_37 0 2769))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_36 2252 1816 (by decide +kernel)) (Block.ok.part holds36_37 0 2769 (by decide +kernel)))

theorem holds35_31 : Block.ok 8 data35_31 :=
  Block.pass (b := (Block.add (Block.part data36_35 1837 2231) (Block.part data36_36 0 2252))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_35 1837 2231 (by decide +kernel)) (Block.ok.part holds36_36 0 2252 (by decide +kernel)))

theorem holds35_30 : Block.ok 8 data35_30 :=
  Block.pass (b := (Block.add (Block.part data36_34 1274 2794) (Block.part data36_35 0 1837))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_34 1274 2794 (by decide +kernel)) (Block.ok.part holds36_35 0 1837 (by decide +kernel)))

theorem holds35_29 : Block.ok 8 data35_29 :=
  Block.pass (b := (Block.add (Block.part data36_33 887 3182) (Block.part data36_34 0 1274))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_33 887 3182 (by decide +kernel)) (Block.ok.part holds36_34 0 1274 (by decide +kernel)))

theorem holds35_28 : Block.ok 8 data35_28 :=
  Block.pass (b := (Block.add (Block.part data36_32 579 3489) (Block.part data36_33 0 887))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_32 579 3489 (by decide +kernel)) (Block.ok.part holds36_33 0 887 (by decide +kernel)))

theorem holds35_27 : Block.ok 8 data35_27 :=
  Block.pass (b := (Block.add (Block.part data36_30 4033 35) (Block.add data36_31 (Block.part data36_32 0 579)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_30 4033 35 (by decide +kernel)) (Block.ok.add holds36_31 (Block.ok.part holds36_32 0 579 (by decide +kernel))))
