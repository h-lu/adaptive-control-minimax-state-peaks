module

public import PeakReview.Proofs.Press12.Part00144

/-! Terminal root 12. The kernel checks every transition on 146,970 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds34_96 : Block.ok 12 data34_96 :=
  Block.pass (b := (Block.add (Block.part data35_108 3686 389) (Block.add data35_109 (Block.part data35_110 0 51)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_108 3686 389 (by decide +kernel)) (Block.ok.add holds35_109 (Block.ok.part holds35_110 0 51 (by decide +kernel))))

theorem holds34_95 : Block.ok 12 data34_95 :=
  Block.pass (b := (Block.add (Block.part data35_107 3344 732) (Block.part data35_108 0 3686))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_107 3344 732 (by decide +kernel)) (Block.ok.part holds35_108 0 3686 (by decide +kernel)))

theorem holds34_94 : Block.ok 12 data34_94 :=
  Block.pass (b := (Block.add (Block.part data35_106 2917 1159) (Block.part data35_107 0 3344))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_106 2917 1159 (by decide +kernel)) (Block.ok.part holds35_107 0 3344 (by decide +kernel)))

theorem holds34_93 : Block.ok 12 data34_93 :=
  Block.pass (b := (Block.add (Block.part data35_105 2459 1616) (Block.part data35_106 0 2917))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_105 2459 1616 (by decide +kernel)) (Block.ok.part holds35_106 0 2917 (by decide +kernel)))

theorem holds34_92 : Block.ok 12 data34_92 :=
  Block.pass (b := (Block.add (Block.part data35_104 1960 2116) (Block.part data35_105 0 2459))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_104 1960 2116 (by decide +kernel)) (Block.ok.part holds35_105 0 2459 (by decide +kernel)))

theorem holds34_91 : Block.ok 12 data34_91 :=
  Block.pass (b := (Block.add (Block.part data35_103 1520 2556) (Block.part data35_104 0 1960))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_103 1520 2556 (by decide +kernel)) (Block.ok.part holds35_104 0 1960 (by decide +kernel)))

theorem holds34_90 : Block.ok 12 data34_90 :=
  Block.pass (b := (Block.add (Block.part data35_102 1157 2918) (Block.part data35_103 0 1520))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_102 1157 2918 (by decide +kernel)) (Block.ok.part holds35_103 0 1520 (by decide +kernel)))

theorem holds34_89 : Block.ok 12 data34_89 :=
  Block.pass (b := (Block.add (Block.part data35_101 719 3357) (Block.part data35_102 0 1157))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_101 719 3357 (by decide +kernel)) (Block.ok.part holds35_102 0 1157 (by decide +kernel)))

theorem holds34_88 : Block.ok 12 data34_88 :=
  Block.pass (b := (Block.add (Block.part data35_100 210 3866) (Block.part data35_101 0 719))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_100 210 3866 (by decide +kernel)) (Block.ok.part holds35_101 0 719 (by decide +kernel)))

theorem holds34_87 : Block.ok 12 data34_87 :=
  Block.pass (b := (Block.add (Block.part data35_98 3782 294) (Block.add data35_99 (Block.part data35_100 0 210)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_98 3782 294 (by decide +kernel)) (Block.ok.add holds35_99 (Block.ok.part holds35_100 0 210 (by decide +kernel))))

theorem holds34_86 : Block.ok 12 data34_86 :=
  Block.pass (b := (Block.add (Block.part data35_97 3241 835) (Block.part data35_98 0 3782))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_97 3241 835 (by decide +kernel)) (Block.ok.part holds35_98 0 3782 (by decide +kernel)))

theorem holds34_85 : Block.ok 12 data34_85 :=
  Block.pass (b := (Block.add (Block.part data35_96 2722 1353) (Block.part data35_97 0 3241))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_96 2722 1353 (by decide +kernel)) (Block.ok.part holds35_97 0 3241 (by decide +kernel)))

theorem holds34_84 : Block.ok 12 data34_84 :=
  Block.pass (b := (Block.add (Block.part data35_95 2027 2049) (Block.part data35_96 0 2722))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_95 2027 2049 (by decide +kernel)) (Block.ok.part holds35_96 0 2722 (by decide +kernel)))

theorem holds34_83 : Block.ok 12 data34_83 :=
  Block.pass (b := (Block.add (Block.part data35_94 1442 2634) (Block.part data35_95 0 2027))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_94 1442 2634 (by decide +kernel)) (Block.ok.part holds35_95 0 2027 (by decide +kernel)))

theorem holds34_82 : Block.ok 12 data34_82 :=
  Block.pass (b := (Block.add (Block.part data35_93 852 3223) (Block.part data35_94 0 1442))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_93 852 3223 (by decide +kernel)) (Block.ok.part holds35_94 0 1442 (by decide +kernel)))

theorem holds34_81 : Block.ok 12 data34_81 :=
  Block.pass (b := (Block.add (Block.part data35_92 315 3761) (Block.part data35_93 0 852))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_92 315 3761 (by decide +kernel)) (Block.ok.part holds35_93 0 852 (by decide +kernel)))

theorem holds34_80 : Block.ok 12 data34_80 :=
  Block.pass (b := (Block.add (Block.part data35_90 3705 371) (Block.add data35_91 (Block.part data35_92 0 315)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_90 3705 371 (by decide +kernel)) (Block.ok.add holds35_91 (Block.ok.part holds35_92 0 315 (by decide +kernel))))

theorem holds34_79 : Block.ok 12 data34_79 :=
  Block.pass (b := (Block.add (Block.part data35_89 3084 991) (Block.part data35_90 0 3705))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_89 3084 991 (by decide +kernel)) (Block.ok.part holds35_90 0 3705 (by decide +kernel)))

theorem holds34_78 : Block.ok 12 data34_78 :=
  Block.pass (b := (Block.add (Block.part data35_88 2455 1621) (Block.part data35_89 0 3084))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_88 2455 1621 (by decide +kernel)) (Block.ok.part holds35_89 0 3084 (by decide +kernel)))

theorem holds34_77 : Block.ok 12 data34_77 :=
  Block.pass (b := (Block.add (Block.part data35_87 1853 2223) (Block.part data35_88 0 2455))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_87 1853 2223 (by decide +kernel)) (Block.ok.part holds35_88 0 2455 (by decide +kernel)))

theorem holds34_76 : Block.ok 12 data34_76 :=
  Block.pass (b := (Block.add (Block.part data35_86 1287 2788) (Block.part data35_87 0 1853))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_86 1287 2788 (by decide +kernel)) (Block.ok.part holds35_87 0 1853 (by decide +kernel)))

theorem holds34_75 : Block.ok 12 data34_75 :=
  Block.pass (b := (Block.add (Block.part data35_85 680 3396) (Block.part data35_86 0 1287))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_85 680 3396 (by decide +kernel)) (Block.ok.part holds35_86 0 1287 (by decide +kernel)))

theorem holds34_74 : Block.ok 12 data34_74 :=
  Block.pass (b := (Block.add (Block.part data35_83 3918 157) (Block.add data35_84 (Block.part data35_85 0 680)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_83 3918 157 (by decide +kernel)) (Block.ok.add holds35_84 (Block.ok.part holds35_85 0 680 (by decide +kernel))))

theorem holds34_73 : Block.ok 12 data34_73 :=
  Block.pass (b := (Block.add (Block.part data35_82 3184 892) (Block.part data35_83 0 3918))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_82 3184 892 (by decide +kernel)) (Block.ok.part holds35_83 0 3918 (by decide +kernel)))

theorem holds34_72 : Block.ok 12 data34_72 :=
  Block.pass (b := (Block.add (Block.part data35_81 2442 1634) (Block.part data35_82 0 3184))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_81 2442 1634 (by decide +kernel)) (Block.ok.part holds35_82 0 3184 (by decide +kernel)))

theorem holds34_71 : Block.ok 12 data34_71 :=
  Block.pass (b := (Block.add (Block.part data35_80 1813 2262) (Block.part data35_81 0 2442))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_80 1813 2262 (by decide +kernel)) (Block.ok.part holds35_81 0 2442 (by decide +kernel)))

theorem holds34_70 : Block.ok 12 data34_70 :=
  Block.pass (b := (Block.add (Block.part data35_79 1285 2791) (Block.part data35_80 0 1813))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_79 1285 2791 (by decide +kernel)) (Block.ok.part holds35_80 0 1813 (by decide +kernel)))

theorem holds34_69 : Block.ok 12 data34_69 :=
  Block.pass (b := (Block.add (Block.part data35_78 863 3213) (Block.part data35_79 0 1285))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_78 863 3213 (by decide +kernel)) (Block.ok.part holds35_79 0 1285 (by decide +kernel)))

theorem holds34_68 : Block.ok 12 data34_68 :=
  Block.pass (b := (Block.add (Block.part data35_77 483 3592) (Block.part data35_78 0 863))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_77 483 3592 (by decide +kernel)) (Block.ok.part holds35_78 0 863 (by decide +kernel)))

theorem holds34_67 : Block.ok 12 data34_67 :=
  Block.pass (b := (Block.add (Block.part data35_76 76 4000) (Block.part data35_77 0 483))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_76 76 4000 (by decide +kernel)) (Block.ok.part holds35_77 0 483 (by decide +kernel)))

theorem holds34_66 : Block.ok 12 data34_66 :=
  Block.pass (b := (Block.add (Block.part data35_74 3778 297) (Block.add data35_75 (Block.part data35_76 0 76)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_74 3778 297 (by decide +kernel)) (Block.ok.add holds35_75 (Block.ok.part holds35_76 0 76 (by decide +kernel))))

theorem holds34_65 : Block.ok 12 data34_65 :=
  Block.pass (b := (Block.add (Block.part data35_73 3302 774) (Block.part data35_74 0 3778))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_73 3302 774 (by decide +kernel)) (Block.ok.part holds35_74 0 3778 (by decide +kernel)))

theorem holds34_64 : Block.ok 12 data34_64 :=
  Block.pass (b := (Block.add (Block.part data35_72 2816 1260) (Block.part data35_73 0 3302))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_72 2816 1260 (by decide +kernel)) (Block.ok.part holds35_73 0 3302 (by decide +kernel)))

theorem holds34_63 : Block.ok 12 data34_63 :=
  Block.pass (b := (Block.add (Block.part data35_71 2297 1778) (Block.part data35_72 0 2816))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_71 2297 1778 (by decide +kernel)) (Block.ok.part holds35_72 0 2816 (by decide +kernel)))

theorem holds34_62 : Block.ok 12 data34_62 :=
  Block.pass (b := (Block.add (Block.part data35_70 1875 2201) (Block.part data35_71 0 2297))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_70 1875 2201 (by decide +kernel)) (Block.ok.part holds35_71 0 2297 (by decide +kernel)))

theorem holds34_61 : Block.ok 12 data34_61 :=
  Block.pass (b := (Block.add (Block.part data35_69 1306 2770) (Block.part data35_70 0 1875))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_69 1306 2770 (by decide +kernel)) (Block.ok.part holds35_70 0 1875 (by decide +kernel)))
