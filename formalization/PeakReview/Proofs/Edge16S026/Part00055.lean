module

public import PeakReview.Proofs.Edge16S026.Part00048

/-! Terminal root 16. The kernel checks every transition on 167,074 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_11 3173 830) (Block.part data21_12 0 2690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3173 830 (by decide +kernel)) (Block.ok.part holds21_12 0 2690 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_10 3598 404) (Block.part data21_11 0 3173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3598 404 (by decide +kernel)) (Block.ok.part holds21_11 0 3173 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_9 3888 114) (Block.part data21_10 0 3598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3888 114 (by decide +kernel)) (Block.ok.part holds21_10 0 3598 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.part data21_9 146 3742)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 146 3742 (by decide +kernel))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 393 3610) (Block.part data21_9 0 146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 393 3610 (by decide +kernel)) (Block.ok.part holds21_9 0 146 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 644 3358) (Block.part data21_8 0 393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 644 3358 (by decide +kernel)) (Block.ok.part holds21_8 0 393 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 1012 2990) (Block.part data21_7 0 644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1012 2990 (by decide +kernel)) (Block.ok.part holds21_7 0 644 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 1466 2537) (Block.part data21_6 0 1012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1466 2537 (by decide +kernel)) (Block.ok.part holds21_6 0 1012 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 1852 2150) (Block.part data21_5 0 1466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1852 2150 (by decide +kernel)) (Block.ok.part holds21_5 0 1466 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2296 1706) (Block.part data21_4 0 1852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2296 1706 (by decide +kernel)) (Block.ok.part holds21_4 0 1852 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2726 1277) (Block.part data21_3 0 2296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2726 1277 (by decide +kernel)) (Block.ok.part holds21_3 0 2296 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3115 887) (Block.part data21_2 0 2726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3115 887 (by decide +kernel)) (Block.ok.part holds21_2 0 2726 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3595 407) (Block.part data21_1 0 3115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3595 407 (by decide +kernel)) (Block.ok.part holds21_1 0 3115 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3595)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3595 (by decide +kernel))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part data20_68 3902 74) data20_69)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_68 3902 74 (by decide +kernel)) holds20_69)

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part data20_67 3558 418) (Block.part data20_68 0 3902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_67 3558 418 (by decide +kernel)) (Block.ok.part holds20_68 0 3902 (by decide +kernel)))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_66 3234 742) (Block.part data20_67 0 3558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_66 3234 742 (by decide +kernel)) (Block.ok.part holds20_67 0 3558 (by decide +kernel)))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_65 2927 1049) (Block.part data20_66 0 3234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_65 2927 1049 (by decide +kernel)) (Block.ok.part holds20_66 0 3234 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_64 2482 1494) (Block.part data20_65 0 2927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_64 2482 1494 (by decide +kernel)) (Block.ok.part holds20_65 0 2927 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_63 2000 1976) (Block.part data20_64 0 2482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_63 2000 1976 (by decide +kernel)) (Block.ok.part holds20_64 0 2482 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_62 1499 2477) (Block.part data20_63 0 2000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_62 1499 2477 (by decide +kernel)) (Block.ok.part holds20_63 0 2000 (by decide +kernel)))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_61 911 3066) (Block.part data20_62 0 1499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_61 911 3066 (by decide +kernel)) (Block.ok.part holds20_62 0 1499 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_60 218 3758) (Block.part data20_61 0 911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_60 218 3758 (by decide +kernel)) (Block.ok.part holds20_61 0 911 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_58 3593 383) (Block.add data20_59 (Block.part data20_60 0 218)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 3593 383 (by decide +kernel)) (Block.ok.add holds20_59 (Block.ok.part holds20_60 0 218 (by decide +kernel))))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_57 2984 992) (Block.part data20_58 0 3593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 2984 992 (by decide +kernel)) (Block.ok.part holds20_58 0 3593 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_56 2298 1678) (Block.part data20_57 0 2984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 2298 1678 (by decide +kernel)) (Block.ok.part holds20_57 0 2984 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_55 1610 2366) (Block.part data20_56 0 2298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 1610 2366 (by decide +kernel)) (Block.ok.part holds20_56 0 2298 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_54 1038 2938) (Block.part data20_55 0 1610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 1038 2938 (by decide +kernel)) (Block.ok.part holds20_55 0 1610 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_53 527 3449) (Block.part data20_54 0 1038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 527 3449 (by decide +kernel)) (Block.ok.part holds20_54 0 1038 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_52 58 3919) (Block.part data20_53 0 527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 58 3919 (by decide +kernel)) (Block.ok.part holds20_53 0 527 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_50 3831 145) (Block.add data20_51 (Block.part data20_52 0 58)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 3831 145 (by decide +kernel)) (Block.ok.add holds20_51 (Block.ok.part holds20_52 0 58 (by decide +kernel))))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_49 3355 621) (Block.part data20_50 0 3831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 3355 621 (by decide +kernel)) (Block.ok.part holds20_50 0 3831 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_48 2997 979) (Block.part data20_49 0 3355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 2997 979 (by decide +kernel)) (Block.ok.part holds20_49 0 3355 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_47 2429 1547) (Block.part data20_48 0 2997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 2429 1547 (by decide +kernel)) (Block.ok.part holds20_48 0 2997 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_46 1884 2092) (Block.part data20_47 0 2429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 1884 2092 (by decide +kernel)) (Block.ok.part holds20_47 0 2429 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_45 1315 2661) (Block.part data20_46 0 1884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 1315 2661 (by decide +kernel)) (Block.ok.part holds20_46 0 1884 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_44 756 3220) (Block.part data20_45 0 1315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 756 3220 (by decide +kernel)) (Block.ok.part holds20_45 0 1315 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_43 214 3763) (Block.part data20_44 0 756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 214 3763 (by decide +kernel)) (Block.ok.part holds20_44 0 756 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_41 3629 347) (Block.add data20_42 (Block.part data20_43 0 214)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 3629 347 (by decide +kernel)) (Block.ok.add holds20_42 (Block.ok.part holds20_43 0 214 (by decide +kernel))))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_40 3016 960) (Block.part data20_41 0 3629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 3016 960 (by decide +kernel)) (Block.ok.part holds20_41 0 3629 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_39 2480 1496) (Block.part data20_40 0 3016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 2480 1496 (by decide +kernel)) (Block.ok.part holds20_40 0 3016 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_38 1791 2185) (Block.part data20_39 0 2480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 1791 2185 (by decide +kernel)) (Block.ok.part holds20_39 0 2480 (by decide +kernel)))
