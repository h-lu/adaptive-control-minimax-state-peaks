module

public import PeakReview.Proofs.Edge16S078.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,429 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_78 : Block.ok 16 data18_78 :=
  Block.pass (b := (Block.add (Block.part data19_89 3512 480) (Block.add data19_90 (Block.part data19_91 0 463)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_89 3512 480 (by decide +kernel)) (Block.ok.add holds19_90 (Block.ok.part holds19_91 0 463 (by decide +kernel))))

theorem holds18_77 : Block.ok 16 data18_77 :=
  Block.pass (b := (Block.add (Block.part data19_88 2577 1416) (Block.part data19_89 0 3512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_88 2577 1416 (by decide +kernel)) (Block.ok.part holds19_89 0 3512 (by decide +kernel)))

theorem holds18_76 : Block.ok 16 data18_76 :=
  Block.pass (b := (Block.add (Block.part data19_87 1587 2405) (Block.part data19_88 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_87 1587 2405 (by decide +kernel)) (Block.ok.part holds19_88 0 2577 (by decide +kernel)))

theorem holds18_75 : Block.ok 16 data18_75 :=
  Block.pass (b := (Block.add (Block.part data19_86 609 3383) (Block.part data19_87 0 1587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_86 609 3383 (by decide +kernel)) (Block.ok.part holds19_87 0 1587 (by decide +kernel)))

theorem holds18_74 : Block.ok 16 data18_74 :=
  Block.pass (b := (Block.add (Block.part data19_84 3800 192) (Block.add data19_85 (Block.part data19_86 0 609)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_84 3800 192 (by decide +kernel)) (Block.ok.add holds19_85 (Block.ok.part holds19_86 0 609 (by decide +kernel))))

theorem holds18_73 : Block.ok 16 data18_73 :=
  Block.pass (b := (Block.add (Block.part data19_83 2902 1090) (Block.part data19_84 0 3800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_83 2902 1090 (by decide +kernel)) (Block.ok.part holds19_84 0 3800 (by decide +kernel)))

theorem holds18_72 : Block.ok 16 data18_72 :=
  Block.pass (b := (Block.add (Block.part data19_82 2117 1875) (Block.part data19_83 0 2902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_82 2117 1875 (by decide +kernel)) (Block.ok.part holds19_83 0 2902 (by decide +kernel)))

theorem holds18_71 : Block.ok 16 data18_71 :=
  Block.pass (b := (Block.add (Block.part data19_81 1304 2688) (Block.part data19_82 0 2117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_81 1304 2688 (by decide +kernel)) (Block.ok.part holds19_82 0 2117 (by decide +kernel)))

theorem holds18_70 : Block.ok 16 data18_70 :=
  Block.pass (b := (Block.add (Block.part data19_80 578 3414) (Block.part data19_81 0 1304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_80 578 3414 (by decide +kernel)) (Block.ok.part holds19_81 0 1304 (by decide +kernel)))

theorem holds18_69 : Block.ok 16 data18_69 :=
  Block.pass (b := (Block.add (Block.part data19_78 3852 140) (Block.add data19_79 (Block.part data19_80 0 578)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_78 3852 140 (by decide +kernel)) (Block.ok.add holds19_79 (Block.ok.part holds19_80 0 578 (by decide +kernel))))

theorem holds18_68 : Block.ok 16 data18_68 :=
  Block.pass (b := (Block.add (Block.part data19_77 3266 727) (Block.part data19_78 0 3852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_77 3266 727 (by decide +kernel)) (Block.ok.part holds19_78 0 3852 (by decide +kernel)))

theorem holds18_67 : Block.ok 16 data18_67 :=
  Block.pass (b := (Block.add (Block.part data19_76 2510 1482) (Block.part data19_77 0 3266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_76 2510 1482 (by decide +kernel)) (Block.ok.part holds19_77 0 3266 (by decide +kernel)))

theorem holds18_66 : Block.ok 16 data18_66 :=
  Block.pass (b := (Block.add (Block.part data19_75 1723 2269) (Block.part data19_76 0 2510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_75 1723 2269 (by decide +kernel)) (Block.ok.part holds19_76 0 2510 (by decide +kernel)))

theorem holds18_65 : Block.ok 16 data18_65 :=
  Block.pass (b := (Block.add (Block.part data19_74 989 3003) (Block.part data19_75 0 1723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_74 989 3003 (by decide +kernel)) (Block.ok.part holds19_75 0 1723 (by decide +kernel)))

theorem holds18_64 : Block.ok 16 data18_64 :=
  Block.pass (b := (Block.add (Block.part data19_73 231 3761) (Block.part data19_74 0 989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_73 231 3761 (by decide +kernel)) (Block.ok.part holds19_74 0 989 (by decide +kernel)))

theorem holds18_63 : Block.ok 16 data18_63 :=
  Block.pass (b := (Block.add (Block.part data19_71 3485 507) (Block.add data19_72 (Block.part data19_73 0 231)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_71 3485 507 (by decide +kernel)) (Block.ok.add holds19_72 (Block.ok.part holds19_73 0 231 (by decide +kernel))))

theorem holds18_62 : Block.ok 16 data18_62 :=
  Block.pass (b := (Block.add (Block.part data19_70 2798 1194) (Block.part data19_71 0 3485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_70 2798 1194 (by decide +kernel)) (Block.ok.part holds19_71 0 3485 (by decide +kernel)))

theorem holds18_61 : Block.ok 16 data18_61 :=
  Block.pass (b := (Block.add (Block.part data19_69 2132 1860) (Block.part data19_70 0 2798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_69 2132 1860 (by decide +kernel)) (Block.ok.part holds19_70 0 2798 (by decide +kernel)))

theorem holds18_60 : Block.ok 16 data18_60 :=
  Block.pass (b := (Block.add (Block.part data19_68 1506 2486) (Block.part data19_69 0 2132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_68 1506 2486 (by decide +kernel)) (Block.ok.part holds19_69 0 2132 (by decide +kernel)))

theorem holds18_59 : Block.ok 16 data18_59 :=
  Block.pass (b := (Block.add (Block.part data19_67 856 3136) (Block.part data19_68 0 1506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_67 856 3136 (by decide +kernel)) (Block.ok.part holds19_68 0 1506 (by decide +kernel)))

theorem holds18_58 : Block.ok 16 data18_58 :=
  Block.pass (b := (Block.add (Block.part data19_66 262 3731) (Block.part data19_67 0 856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_66 262 3731 (by decide +kernel)) (Block.ok.part holds19_67 0 856 (by decide +kernel)))

theorem holds18_57 : Block.ok 16 data18_57 :=
  Block.pass (b := (Block.add (Block.part data19_64 3586 406) (Block.add data19_65 (Block.part data19_66 0 262)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_64 3586 406 (by decide +kernel)) (Block.ok.add holds19_65 (Block.ok.part holds19_66 0 262 (by decide +kernel))))

theorem holds18_56 : Block.ok 16 data18_56 :=
  Block.pass (b := (Block.add (Block.part data19_63 2917 1075) (Block.part data19_64 0 3586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_63 2917 1075 (by decide +kernel)) (Block.ok.part holds19_64 0 3586 (by decide +kernel)))

theorem holds18_55 : Block.ok 16 data18_55 :=
  Block.pass (b := (Block.add (Block.part data19_62 2215 1777) (Block.part data19_63 0 2917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_62 2215 1777 (by decide +kernel)) (Block.ok.part holds19_63 0 2917 (by decide +kernel)))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_61 1464 2528) (Block.part data19_62 0 2215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_61 1464 2528 (by decide +kernel)) (Block.ok.part holds19_62 0 2215 (by decide +kernel)))

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_60 651 3341) (Block.part data19_61 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 651 3341 (by decide +kernel)) (Block.ok.part holds19_61 0 1464 (by decide +kernel)))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_58 3901 91) (Block.add data19_59 (Block.part data19_60 0 651)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 3901 91 (by decide +kernel)) (Block.ok.add holds19_59 (Block.ok.part holds19_60 0 651 (by decide +kernel))))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_57 3244 748) (Block.part data19_58 0 3901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 3244 748 (by decide +kernel)) (Block.ok.part holds19_58 0 3901 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_56 2562 1430) (Block.part data19_57 0 3244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 2562 1430 (by decide +kernel)) (Block.ok.part holds19_57 0 3244 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_55 1973 2020) (Block.part data19_56 0 2562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 1973 2020 (by decide +kernel)) (Block.ok.part holds19_56 0 2562 (by decide +kernel)))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_54 1371 2621) (Block.part data19_55 0 1973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 1371 2621 (by decide +kernel)) (Block.ok.part holds19_55 0 1973 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_53 764 3228) (Block.part data19_54 0 1371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 764 3228 (by decide +kernel)) (Block.ok.part holds19_54 0 1371 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_52 119 3873) (Block.part data19_53 0 764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 119 3873 (by decide +kernel)) (Block.ok.part holds19_53 0 764 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_50 3560 432) (Block.add data19_51 (Block.part data19_52 0 119)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 3560 432 (by decide +kernel)) (Block.ok.add holds19_51 (Block.ok.part holds19_52 0 119 (by decide +kernel))))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_49 3040 952) (Block.part data19_50 0 3560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 3040 952 (by decide +kernel)) (Block.ok.part holds19_50 0 3560 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_48 2565 1427) (Block.part data19_49 0 3040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 2565 1427 (by decide +kernel)) (Block.ok.part holds19_49 0 3040 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_47 2076 1916) (Block.part data19_48 0 2565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 2076 1916 (by decide +kernel)) (Block.ok.part holds19_48 0 2565 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_46 1695 2297) (Block.part data19_47 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 1695 2297 (by decide +kernel)) (Block.ok.part holds19_47 0 2076 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_45 1269 2723) (Block.part data19_46 0 1695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 1269 2723 (by decide +kernel)) (Block.ok.part holds19_46 0 1695 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_44 892 3101) (Block.part data19_45 0 1269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 892 3101 (by decide +kernel)) (Block.ok.part holds19_45 0 1269 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_43 514 3478) (Block.part data19_44 0 892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 514 3478 (by decide +kernel)) (Block.ok.part holds19_44 0 892 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_42 168 3824) (Block.part data19_43 0 514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 168 3824 (by decide +kernel)) (Block.ok.part holds19_43 0 514 (by decide +kernel)))
