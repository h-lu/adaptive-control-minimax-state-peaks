module

public import PeakReview.Proofs.Press12.Part00126

/-! Terminal root 12. The kernel checks every transition on 146,725 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds35_94 : Block.ok 12 data35_94 :=
  Block.pass (b := (Block.add (Block.part data36_105 2589 1484) (Block.part data36_106 0 2963))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_105 2589 1484 (by decide +kernel)) (Block.ok.part holds36_106 0 2963 (by decide +kernel)))

theorem holds35_93 : Block.ok 12 data35_93 :=
  Block.pass (b := (Block.add (Block.part data36_104 2018 2055) (Block.part data36_105 0 2589))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_104 2018 2055 (by decide +kernel)) (Block.ok.part holds36_105 0 2589 (by decide +kernel)))

theorem holds35_92 : Block.ok 12 data35_92 :=
  Block.pass (b := (Block.add (Block.part data36_103 1429 2644) (Block.part data36_104 0 2018))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_103 1429 2644 (by decide +kernel)) (Block.ok.part holds36_104 0 2018 (by decide +kernel)))

theorem holds35_91 : Block.ok 12 data35_91 :=
  Block.pass (b := (Block.add (Block.part data36_102 896 3177) (Block.part data36_103 0 1429))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_102 896 3177 (by decide +kernel)) (Block.ok.part holds36_103 0 1429 (by decide +kernel)))

theorem holds35_90 : Block.ok 12 data35_90 :=
  Block.pass (b := (Block.add (Block.part data36_101 337 3736) (Block.part data36_102 0 896))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_101 337 3736 (by decide +kernel)) (Block.ok.part holds36_102 0 896 (by decide +kernel)))

theorem holds35_89 : Block.ok 12 data35_89 :=
  Block.pass (b := (Block.add (Block.part data36_99 4016 57) (Block.add data36_100 (Block.part data36_101 0 337)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_99 4016 57 (by decide +kernel)) (Block.ok.add holds36_100 (Block.ok.part holds36_101 0 337 (by decide +kernel))))

theorem holds35_88 : Block.ok 12 data35_88 :=
  Block.pass (b := (Block.add (Block.part data36_98 3500 573) (Block.part data36_99 0 4016))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_98 3500 573 (by decide +kernel)) (Block.ok.part holds36_99 0 4016 (by decide +kernel)))

theorem holds35_87 : Block.ok 12 data35_87 :=
  Block.pass (b := (Block.add (Block.part data36_97 2898 1175) (Block.part data36_98 0 3500))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_97 2898 1175 (by decide +kernel)) (Block.ok.part holds36_98 0 3500 (by decide +kernel)))

theorem holds35_86 : Block.ok 12 data35_86 :=
  Block.pass (b := (Block.add (Block.part data36_96 2328 1746) (Block.part data36_97 0 2898))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_96 2328 1746 (by decide +kernel)) (Block.ok.part holds36_97 0 2898 (by decide +kernel)))

theorem holds35_85 : Block.ok 12 data35_85 :=
  Block.pass (b := (Block.add (Block.part data36_95 1682 2391) (Block.part data36_96 0 2328))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_95 1682 2391 (by decide +kernel)) (Block.ok.part holds36_96 0 2328 (by decide +kernel)))

theorem holds35_84 : Block.ok 12 data35_84 :=
  Block.pass (b := (Block.add (Block.part data36_94 1129 2944) (Block.part data36_95 0 1682))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_94 1129 2944 (by decide +kernel)) (Block.ok.part holds36_95 0 1682 (by decide +kernel)))

theorem holds35_83 : Block.ok 12 data35_83 :=
  Block.pass (b := (Block.add (Block.part data36_93 474 3599) (Block.part data36_94 0 1129))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_93 474 3599 (by decide +kernel)) (Block.ok.part holds36_94 0 1129 (by decide +kernel)))

theorem holds35_82 : Block.ok 12 data35_82 :=
  Block.pass (b := (Block.add (Block.part data36_91 3853 220) (Block.add data36_92 (Block.part data36_93 0 474)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_91 3853 220 (by decide +kernel)) (Block.ok.add holds36_92 (Block.ok.part holds36_93 0 474 (by decide +kernel))))

theorem holds35_81 : Block.ok 12 data35_81 :=
  Block.pass (b := (Block.add (Block.part data36_90 3189 884) (Block.part data36_91 0 3853))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_90 3189 884 (by decide +kernel)) (Block.ok.part holds36_91 0 3853 (by decide +kernel)))

theorem holds35_80 : Block.ok 12 data35_80 :=
  Block.pass (b := (Block.add (Block.part data36_89 2517 1556) (Block.part data36_90 0 3189))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_89 2517 1556 (by decide +kernel)) (Block.ok.part holds36_90 0 3189 (by decide +kernel)))

theorem holds35_79 : Block.ok 12 data35_79 :=
  Block.pass (b := (Block.add (Block.part data36_88 1920 2153) (Block.part data36_89 0 2517))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_88 1920 2153 (by decide +kernel)) (Block.ok.part holds36_89 0 2517 (by decide +kernel)))

theorem holds35_78 : Block.ok 12 data35_78 :=
  Block.pass (b := (Block.add (Block.part data36_87 1333 2740) (Block.part data36_88 0 1920))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_87 1333 2740 (by decide +kernel)) (Block.ok.part holds36_88 0 1920 (by decide +kernel)))

theorem holds35_77 : Block.ok 12 data35_77 :=
  Block.pass (b := (Block.add (Block.part data36_86 739 3334) (Block.part data36_87 0 1333))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_86 739 3334 (by decide +kernel)) (Block.ok.part holds36_87 0 1333 (by decide +kernel)))

theorem holds35_76 : Block.ok 12 data35_76 :=
  Block.pass (b := (Block.add (Block.part data36_85 183 3890) (Block.part data36_86 0 739))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_85 183 3890 (by decide +kernel)) (Block.ok.part holds36_86 0 739 (by decide +kernel)))

theorem holds35_75 : Block.ok 12 data35_75 :=
  Block.pass (b := (Block.add (Block.part data36_83 3840 233) (Block.add data36_84 (Block.part data36_85 0 183)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_83 3840 233 (by decide +kernel)) (Block.ok.add holds36_84 (Block.ok.part holds36_85 0 183 (by decide +kernel))))

theorem holds35_74 : Block.ok 12 data35_74 :=
  Block.pass (b := (Block.add (Block.part data36_82 3375 699) (Block.part data36_83 0 3840))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_82 3375 699 (by decide +kernel)) (Block.ok.part holds36_83 0 3840 (by decide +kernel)))

theorem holds35_73 : Block.ok 12 data35_73 :=
  Block.pass (b := (Block.add (Block.part data36_81 2823 1250) (Block.part data36_82 0 3375))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_81 2823 1250 (by decide +kernel)) (Block.ok.part holds36_82 0 3375 (by decide +kernel)))

theorem holds35_72 : Block.ok 12 data35_72 :=
  Block.pass (b := (Block.add (Block.part data36_80 2370 1703) (Block.part data36_81 0 2823))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_80 2370 1703 (by decide +kernel)) (Block.ok.part holds36_81 0 2823 (by decide +kernel)))

theorem holds35_71 : Block.ok 12 data35_71 :=
  Block.pass (b := (Block.add (Block.part data36_79 1993 2080) (Block.part data36_80 0 2370))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_79 1993 2080 (by decide +kernel)) (Block.ok.part holds36_80 0 2370 (by decide +kernel)))

theorem holds35_70 : Block.ok 12 data35_70 :=
  Block.pass (b := (Block.add (Block.part data36_78 1425 2648) (Block.part data36_79 0 1993))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_78 1425 2648 (by decide +kernel)) (Block.ok.part holds36_79 0 1993 (by decide +kernel)))

theorem holds35_69 : Block.ok 12 data35_69 :=
  Block.pass (b := (Block.add (Block.part data36_77 915 3158) (Block.part data36_78 0 1425))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_77 915 3158 (by decide +kernel)) (Block.ok.part holds36_78 0 1425 (by decide +kernel)))

theorem holds35_68 : Block.ok 12 data35_68 :=
  Block.pass (b := (Block.add (Block.part data36_76 285 3788) (Block.part data36_77 0 915))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_76 285 3788 (by decide +kernel)) (Block.ok.part holds36_77 0 915 (by decide +kernel)))

theorem holds35_67 : Block.ok 12 data35_67 :=
  Block.pass (b := (Block.add (Block.part data36_74 3710 363) (Block.add data36_75 (Block.part data36_76 0 285)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_74 3710 363 (by decide +kernel)) (Block.ok.add holds36_75 (Block.ok.part holds36_76 0 285 (by decide +kernel))))

theorem holds35_66 : Block.ok 12 data35_66 :=
  Block.pass (b := (Block.add (Block.part data36_73 3014 1059) (Block.part data36_74 0 3710))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_73 3014 1059 (by decide +kernel)) (Block.ok.part holds36_74 0 3710 (by decide +kernel)))

theorem holds35_65 : Block.ok 12 data35_65 :=
  Block.pass (b := (Block.add (Block.part data36_72 2478 1595) (Block.part data36_73 0 3014))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_72 2478 1595 (by decide +kernel)) (Block.ok.part holds36_73 0 3014 (by decide +kernel)))

theorem holds35_64 : Block.ok 12 data35_64 :=
  Block.pass (b := (Block.add (Block.part data36_71 2158 1915) (Block.part data36_72 0 2478))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_71 2158 1915 (by decide +kernel)) (Block.ok.part holds36_72 0 2478 (by decide +kernel)))

theorem holds35_63 : Block.ok 12 data35_63 :=
  Block.pass (b := (Block.add (Block.part data36_70 1974 2099) (Block.part data36_71 0 2158))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_70 1974 2099 (by decide +kernel)) (Block.ok.part holds36_71 0 2158 (by decide +kernel)))

theorem holds35_62 : Block.ok 12 data35_62 :=
  Block.pass (b := (Block.add (Block.part data36_69 1821 2252) (Block.part data36_70 0 1974))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_69 1821 2252 (by decide +kernel)) (Block.ok.part holds36_70 0 1974 (by decide +kernel)))

theorem holds35_61 : Block.ok 12 data35_61 :=
  Block.pass (b := (Block.add (Block.part data36_68 1795 2279) (Block.part data36_69 0 1821))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_68 1795 2279 (by decide +kernel)) (Block.ok.part holds36_69 0 1821 (by decide +kernel)))

theorem holds35_60 : Block.ok 12 data35_60 :=
  Block.pass (b := (Block.add (Block.part data36_67 1650 2423) (Block.part data36_68 0 1795))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_67 1650 2423 (by decide +kernel)) (Block.ok.part holds36_68 0 1795 (by decide +kernel)))

theorem holds35_59 : Block.ok 12 data35_59 :=
  Block.pass (b := (Block.add (Block.part data36_66 1552 2521) (Block.part data36_67 0 1650))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_66 1552 2521 (by decide +kernel)) (Block.ok.part holds36_67 0 1650 (by decide +kernel)))
