module

public import PeakReview.Proofs.Edge16S084.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,542 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_97 : Block.ok 16 data20_97 :=
  Block.pass (b := (Block.add (Block.part data21_99 1440 2574) (Block.part data21_100 0 1526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_99 1440 2574 (by decide +kernel)) (Block.ok.part holds21_100 0 1526 (by decide +kernel)))

theorem holds20_96 : Block.ok 16 data20_96 :=
  Block.pass (b := (Block.add (Block.part data21_98 1355 2659) (Block.part data21_99 0 1440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_98 1355 2659 (by decide +kernel)) (Block.ok.part holds21_99 0 1440 (by decide +kernel)))

theorem holds20_95 : Block.ok 16 data20_95 :=
  Block.pass (b := (Block.add (Block.part data21_97 1175 2839) (Block.part data21_98 0 1355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_97 1175 2839 (by decide +kernel)) (Block.ok.part holds21_98 0 1355 (by decide +kernel)))

theorem holds20_94 : Block.ok 16 data20_94 :=
  Block.pass (b := (Block.add (Block.part data21_96 930 3084) (Block.part data21_97 0 1175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_96 930 3084 (by decide +kernel)) (Block.ok.part holds21_97 0 1175 (by decide +kernel)))

theorem holds20_93 : Block.ok 16 data20_93 :=
  Block.pass (b := (Block.add (Block.part data21_95 583 3431) (Block.part data21_96 0 930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_95 583 3431 (by decide +kernel)) (Block.ok.part holds21_96 0 930 (by decide +kernel)))

theorem holds20_92 : Block.ok 16 data20_92 :=
  Block.pass (b := (Block.add (Block.part data21_94 477 3537) (Block.part data21_95 0 583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_94 477 3537 (by decide +kernel)) (Block.ok.part holds21_95 0 583 (by decide +kernel)))

theorem holds20_91 : Block.ok 16 data20_91 :=
  Block.pass (b := (Block.add (Block.part data21_93 603 3411) (Block.part data21_94 0 477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_93 603 3411 (by decide +kernel)) (Block.ok.part holds21_94 0 477 (by decide +kernel)))

theorem holds20_90 : Block.ok 16 data20_90 :=
  Block.pass (b := (Block.add (Block.part data21_92 574 3440) (Block.part data21_93 0 603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_92 574 3440 (by decide +kernel)) (Block.ok.part holds21_93 0 603 (by decide +kernel)))

theorem holds20_89 : Block.ok 16 data20_89 :=
  Block.pass (b := (Block.add (Block.part data21_91 455 3559) (Block.part data21_92 0 574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_91 455 3559 (by decide +kernel)) (Block.ok.part holds21_92 0 574 (by decide +kernel)))

theorem holds20_88 : Block.ok 16 data20_88 :=
  Block.pass (b := (Block.add (Block.part data21_90 238 3776) (Block.part data21_91 0 455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_90 238 3776 (by decide +kernel)) (Block.ok.part holds21_91 0 455 (by decide +kernel)))

theorem holds20_87 : Block.ok 16 data20_87 :=
  Block.pass (b := (Block.add (Block.part data21_88 3985 29) (Block.add data21_89 (Block.part data21_90 0 238)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_88 3985 29 (by decide +kernel)) (Block.ok.add holds21_89 (Block.ok.part holds21_90 0 238 (by decide +kernel))))

theorem holds20_86 : Block.ok 16 data20_86 :=
  Block.pass (b := (Block.add (Block.part data21_87 3814 200) (Block.part data21_88 0 3985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_87 3814 200 (by decide +kernel)) (Block.ok.part holds21_88 0 3985 (by decide +kernel)))

theorem holds20_85 : Block.ok 16 data20_85 :=
  Block.pass (b := (Block.add (Block.part data21_86 3519 495) (Block.part data21_87 0 3814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_86 3519 495 (by decide +kernel)) (Block.ok.part holds21_87 0 3814 (by decide +kernel)))

theorem holds20_84 : Block.ok 16 data20_84 :=
  Block.pass (b := (Block.add (Block.part data21_85 3336 678) (Block.part data21_86 0 3519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_85 3336 678 (by decide +kernel)) (Block.ok.part holds21_86 0 3519 (by decide +kernel)))

theorem holds20_83 : Block.ok 16 data20_83 :=
  Block.pass (b := (Block.add (Block.part data21_84 2959 1054) (Block.part data21_85 0 3336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_84 2959 1054 (by decide +kernel)) (Block.ok.part holds21_85 0 3336 (by decide +kernel)))

theorem holds20_82 : Block.ok 16 data20_82 :=
  Block.pass (b := (Block.add (Block.part data21_83 2583 1431) (Block.part data21_84 0 2959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_83 2583 1431 (by decide +kernel)) (Block.ok.part holds21_84 0 2959 (by decide +kernel)))

theorem holds20_81 : Block.ok 16 data20_81 :=
  Block.pass (b := (Block.add (Block.part data21_82 2161 1853) (Block.part data21_83 0 2583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_82 2161 1853 (by decide +kernel)) (Block.ok.part holds21_83 0 2583 (by decide +kernel)))

theorem holds20_80 : Block.ok 16 data20_80 :=
  Block.pass (b := (Block.add (Block.part data21_81 1839 2175) (Block.part data21_82 0 2161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_81 1839 2175 (by decide +kernel)) (Block.ok.part holds21_82 0 2161 (by decide +kernel)))

theorem holds20_79 : Block.ok 16 data20_79 :=
  Block.pass (b := (Block.add (Block.part data21_80 1493 2521) (Block.part data21_81 0 1839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_80 1493 2521 (by decide +kernel)) (Block.ok.part holds21_81 0 1839 (by decide +kernel)))

theorem holds20_78 : Block.ok 16 data20_78 :=
  Block.pass (b := (Block.add (Block.part data21_79 1194 2820) (Block.part data21_80 0 1493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_79 1194 2820 (by decide +kernel)) (Block.ok.part holds21_80 0 1493 (by decide +kernel)))

theorem holds20_77 : Block.ok 16 data20_77 :=
  Block.pass (b := (Block.add (Block.part data21_78 738 3276) (Block.part data21_79 0 1194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_78 738 3276 (by decide +kernel)) (Block.ok.part holds21_79 0 1194 (by decide +kernel)))

theorem holds20_76 : Block.ok 16 data20_76 :=
  Block.pass (b := (Block.add (Block.part data21_77 352 3662) (Block.part data21_78 0 738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_77 352 3662 (by decide +kernel)) (Block.ok.part holds21_78 0 738 (by decide +kernel)))

theorem holds20_75 : Block.ok 16 data20_75 :=
  Block.pass (b := (Block.add (Block.part data21_75 3947 67) (Block.add data21_76 (Block.part data21_77 0 352)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_75 3947 67 (by decide +kernel)) (Block.ok.add holds21_76 (Block.ok.part holds21_77 0 352 (by decide +kernel))))

theorem holds20_74 : Block.ok 16 data20_74 :=
  Block.pass (b := (Block.add (Block.part data21_74 3560 454) (Block.part data21_75 0 3947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_74 3560 454 (by decide +kernel)) (Block.ok.part holds21_75 0 3947 (by decide +kernel)))

theorem holds20_73 : Block.ok 16 data20_73 :=
  Block.pass (b := (Block.add (Block.part data21_73 3234 780) (Block.part data21_74 0 3560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_73 3234 780 (by decide +kernel)) (Block.ok.part holds21_74 0 3560 (by decide +kernel)))

theorem holds20_72 : Block.ok 16 data20_72 :=
  Block.pass (b := (Block.add (Block.part data21_72 2941 1073) (Block.part data21_73 0 3234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_72 2941 1073 (by decide +kernel)) (Block.ok.part holds21_73 0 3234 (by decide +kernel)))

theorem holds20_71 : Block.ok 16 data20_71 :=
  Block.pass (b := (Block.add (Block.part data21_71 2548 1466) (Block.part data21_72 0 2941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_71 2548 1466 (by decide +kernel)) (Block.ok.part holds21_72 0 2941 (by decide +kernel)))

theorem holds20_70 : Block.ok 16 data20_70 :=
  Block.pass (b := (Block.add (Block.part data21_70 2065 1949) (Block.part data21_71 0 2548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_70 2065 1949 (by decide +kernel)) (Block.ok.part holds21_71 0 2548 (by decide +kernel)))

theorem holds20_69 : Block.ok 16 data20_69 :=
  Block.pass (b := (Block.add (Block.part data21_69 1633 2381) (Block.part data21_70 0 2065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_69 1633 2381 (by decide +kernel)) (Block.ok.part holds21_70 0 2065 (by decide +kernel)))

theorem holds20_68 : Block.ok 16 data20_68 :=
  Block.pass (b := (Block.add (Block.part data21_68 1304 2710) (Block.part data21_69 0 1633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_68 1304 2710 (by decide +kernel)) (Block.ok.part holds21_69 0 1633 (by decide +kernel)))

theorem holds20_67 : Block.ok 16 data20_67 :=
  Block.pass (b := (Block.add (Block.part data21_67 878 3136) (Block.part data21_68 0 1304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_67 878 3136 (by decide +kernel)) (Block.ok.part holds21_68 0 1304 (by decide +kernel)))

theorem holds20_66 : Block.ok 16 data20_66 :=
  Block.pass (b := (Block.add (Block.part data21_66 424 3590) (Block.part data21_67 0 878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_66 424 3590 (by decide +kernel)) (Block.ok.part holds21_67 0 878 (by decide +kernel)))

theorem holds20_65 : Block.ok 16 data20_65 :=
  Block.pass (b := (Block.add (Block.part data21_65 32 3982) (Block.part data21_66 0 424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_65 32 3982 (by decide +kernel)) (Block.ok.part holds21_66 0 424 (by decide +kernel)))

theorem holds20_64 : Block.ok 16 data20_64 :=
  Block.pass (b := (Block.add (Block.part data21_63 3557 457) (Block.add data21_64 (Block.part data21_65 0 32)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_63 3557 457 (by decide +kernel)) (Block.ok.add holds21_64 (Block.ok.part holds21_65 0 32 (by decide +kernel))))

theorem holds20_63 : Block.ok 16 data20_63 :=
  Block.pass (b := (Block.add (Block.part data21_62 3162 852) (Block.part data21_63 0 3557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_62 3162 852 (by decide +kernel)) (Block.ok.part holds21_63 0 3557 (by decide +kernel)))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.add (Block.part data21_61 2798 1216) (Block.part data21_62 0 3162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_61 2798 1216 (by decide +kernel)) (Block.ok.part holds21_62 0 3162 (by decide +kernel)))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.add (Block.part data21_60 2592 1422) (Block.part data21_61 0 2798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_60 2592 1422 (by decide +kernel)) (Block.ok.part holds21_61 0 2798 (by decide +kernel)))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part data21_59 2263 1751) (Block.part data21_60 0 2592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_59 2263 1751 (by decide +kernel)) (Block.ok.part holds21_60 0 2592 (by decide +kernel)))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part data21_58 2039 1975) (Block.part data21_59 0 2263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_58 2039 1975 (by decide +kernel)) (Block.ok.part holds21_59 0 2263 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_57 1699 2315) (Block.part data21_58 0 2039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_57 1699 2315 (by decide +kernel)) (Block.ok.part holds21_58 0 2039 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_56 1525 2488) (Block.part data21_57 0 1699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 1525 2488 (by decide +kernel)) (Block.ok.part holds21_57 0 1699 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_55 1211 2803) (Block.part data21_56 0 1525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 1211 2803 (by decide +kernel)) (Block.ok.part holds21_56 0 1525 (by decide +kernel)))
