module

public import PeakReview.Proofs.Press8.Part00055

/-! Terminal root 8. The kernel checks every transition on 146,489 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds40_111 : Block.ok 8 data40_111 :=
  Block.pass (b := (Block.add (Block.part data41_87 1174 2905) (Block.part data41_88 0 347))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_87 1174 2905 (by decide +kernel)) (Block.ok.part holds41_88 0 347 (by decide +kernel)))

theorem holds40_110 : Block.ok 8 data40_110 :=
  Block.pass (b := (Block.add (Block.part data41_86 2065 2014) (Block.part data41_87 0 1174))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_86 2065 2014 (by decide +kernel)) (Block.ok.part holds41_87 0 1174 (by decide +kernel)))

theorem holds40_109 : Block.ok 8 data40_109 :=
  Block.pass (b := (Block.add (Block.part data41_85 2937 1142) (Block.part data41_86 0 2065))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_85 2937 1142 (by decide +kernel)) (Block.ok.part holds41_86 0 2065 (by decide +kernel)))

theorem holds40_108 : Block.ok 8 data40_108 :=
  Block.pass (b := (Block.add (Block.part data41_84 3731 348) (Block.part data41_85 0 2937))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_84 3731 348 (by decide +kernel)) (Block.ok.part holds41_85 0 2937 (by decide +kernel)))

theorem holds40_107 : Block.ok 8 data40_107 :=
  Block.pass (b := (Block.part data41_84 345 3386)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_84 345 3386 (by decide +kernel))

theorem holds40_106 : Block.ok 8 data40_106 :=
  Block.pass (b := (Block.add (Block.part data41_83 1078 3001) (Block.part data41_84 0 345))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_83 1078 3001 (by decide +kernel)) (Block.ok.part holds41_84 0 345 (by decide +kernel)))

theorem holds40_105 : Block.ok 8 data40_105 :=
  Block.pass (b := (Block.add (Block.part data41_82 1964 2115) (Block.part data41_83 0 1078))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_82 1964 2115 (by decide +kernel)) (Block.ok.part holds41_83 0 1078 (by decide +kernel)))

theorem holds40_104 : Block.ok 8 data40_104 :=
  Block.pass (b := (Block.add (Block.part data41_81 2711 1368) (Block.part data41_82 0 1964))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_81 2711 1368 (by decide +kernel)) (Block.ok.part holds41_82 0 1964 (by decide +kernel)))

theorem holds40_103 : Block.ok 8 data40_103 :=
  Block.pass (b := (Block.add (Block.part data41_80 3342 737) (Block.part data41_81 0 2711))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_80 3342 737 (by decide +kernel)) (Block.ok.part holds41_81 0 2711 (by decide +kernel)))

theorem holds40_102 : Block.ok 8 data40_102 :=
  Block.pass (b := (Block.add (Block.part data41_79 3909 170) (Block.part data41_80 0 3342))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_79 3909 170 (by decide +kernel)) (Block.ok.part holds41_80 0 3342 (by decide +kernel)))

theorem holds40_101 : Block.ok 8 data40_101 :=
  Block.pass (b := (Block.part data41_79 520 3389)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_79 520 3389 (by decide +kernel))

theorem holds40_100 : Block.ok 8 data40_100 :=
  Block.pass (b := (Block.add (Block.part data41_78 1123 2956) (Block.part data41_79 0 520))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_78 1123 2956 (by decide +kernel)) (Block.ok.part holds41_79 0 520 (by decide +kernel)))

theorem holds40_99 : Block.ok 8 data40_99 :=
  Block.pass (b := (Block.add (Block.part data41_77 1633 2446) (Block.part data41_78 0 1123))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_77 1633 2446 (by decide +kernel)) (Block.ok.part holds41_78 0 1123 (by decide +kernel)))

theorem holds40_98 : Block.ok 8 data40_98 :=
  Block.pass (b := (Block.add (Block.part data41_76 2217 1862) (Block.part data41_77 0 1633))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_76 2217 1862 (by decide +kernel)) (Block.ok.part holds41_77 0 1633 (by decide +kernel)))

theorem holds40_97 : Block.ok 8 data40_97 :=
  Block.pass (b := (Block.add (Block.part data41_75 2643 1436) (Block.part data41_76 0 2217))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_75 2643 1436 (by decide +kernel)) (Block.ok.part holds41_76 0 2217 (by decide +kernel)))

theorem holds40_96 : Block.ok 8 data40_96 :=
  Block.pass (b := (Block.add (Block.part data41_74 3019 1060) (Block.part data41_75 0 2643))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_74 3019 1060 (by decide +kernel)) (Block.ok.part holds41_75 0 2643 (by decide +kernel)))

theorem holds40_95 : Block.ok 8 data40_95 :=
  Block.pass (b := (Block.add (Block.part data41_73 3422 657) (Block.part data41_74 0 3019))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_73 3422 657 (by decide +kernel)) (Block.ok.part holds41_74 0 3019 (by decide +kernel)))

theorem holds40_94 : Block.ok 8 data40_94 :=
  Block.pass (b := (Block.add (Block.part data41_72 3844 235) (Block.part data41_73 0 3422))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_72 3844 235 (by decide +kernel)) (Block.ok.part holds41_73 0 3422 (by decide +kernel)))

theorem holds40_93 : Block.ok 8 data40_93 :=
  Block.pass (b := (Block.part data41_72 216 3628)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_72 216 3628 (by decide +kernel))

theorem holds40_92 : Block.ok 8 data40_92 :=
  Block.pass (b := (Block.add (Block.part data41_71 656 3423) (Block.part data41_72 0 216))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_71 656 3423 (by decide +kernel)) (Block.ok.part holds41_72 0 216 (by decide +kernel)))

theorem holds40_91 : Block.ok 8 data40_91 :=
  Block.pass (b := (Block.add (Block.part data41_70 1174 2905) (Block.part data41_71 0 656))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_70 1174 2905 (by decide +kernel)) (Block.ok.part holds41_71 0 656 (by decide +kernel)))

theorem holds40_90 : Block.ok 8 data40_90 :=
  Block.pass (b := (Block.add (Block.part data41_69 1651 2428) (Block.part data41_70 0 1174))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_69 1651 2428 (by decide +kernel)) (Block.ok.part holds41_70 0 1174 (by decide +kernel)))

theorem holds40_89 : Block.ok 8 data40_89 :=
  Block.pass (b := (Block.add (Block.part data41_68 2242 1837) (Block.part data41_69 0 1651))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_68 2242 1837 (by decide +kernel)) (Block.ok.part holds41_69 0 1651 (by decide +kernel)))

theorem holds40_88 : Block.ok 8 data40_88 :=
  Block.pass (b := (Block.add (Block.part data41_67 2850 1229) (Block.part data41_68 0 2242))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_67 2850 1229 (by decide +kernel)) (Block.ok.part holds41_68 0 2242 (by decide +kernel)))

theorem holds40_87 : Block.ok 8 data40_87 :=
  Block.pass (b := (Block.add (Block.part data41_66 3475 604) (Block.part data41_67 0 2850))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_66 3475 604 (by decide +kernel)) (Block.ok.part holds41_67 0 2850 (by decide +kernel)))

theorem holds40_86 : Block.ok 8 data40_86 :=
  Block.pass (b := (Block.part data41_66 124 3351)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_66 124 3351 (by decide +kernel))

theorem holds40_85 : Block.ok 8 data40_85 :=
  Block.pass (b := (Block.add (Block.part data41_65 899 3180) (Block.part data41_66 0 124))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_65 899 3180 (by decide +kernel)) (Block.ok.part holds41_66 0 124 (by decide +kernel)))

theorem holds40_84 : Block.ok 8 data40_84 :=
  Block.pass (b := (Block.add (Block.part data41_64 1588 2491) (Block.part data41_65 0 899))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_64 1588 2491 (by decide +kernel)) (Block.ok.part holds41_65 0 899 (by decide +kernel)))

theorem holds40_83 : Block.ok 8 data40_83 :=
  Block.pass (b := (Block.add (Block.part data41_63 2238 1842) (Block.part data41_64 0 1588))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_63 2238 1842 (by decide +kernel)) (Block.ok.part holds41_64 0 1588 (by decide +kernel)))

theorem holds40_82 : Block.ok 8 data40_82 :=
  Block.pass (b := (Block.add (Block.part data41_62 3102 977) (Block.part data41_63 0 2238))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_62 3102 977 (by decide +kernel)) (Block.ok.part holds41_63 0 2238 (by decide +kernel)))

theorem holds40_81 : Block.ok 8 data40_81 :=
  Block.pass (b := (Block.add (Block.part data41_61 3968 111) (Block.part data41_62 0 3102))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_61 3968 111 (by decide +kernel)) (Block.ok.part holds41_62 0 3102 (by decide +kernel)))

theorem holds40_80 : Block.ok 8 data40_80 :=
  Block.pass (b := (Block.part data41_61 692 3276)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_61 692 3276 (by decide +kernel))

theorem holds40_79 : Block.ok 8 data40_79 :=
  Block.pass (b := (Block.add (Block.part data41_60 1606 2473) (Block.part data41_61 0 692))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_60 1606 2473 (by decide +kernel)) (Block.ok.part holds41_61 0 692 (by decide +kernel)))

theorem holds40_78 : Block.ok 8 data40_78 :=
  Block.pass (b := (Block.add (Block.part data41_59 2488 1591) (Block.part data41_60 0 1606))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_59 2488 1591 (by decide +kernel)) (Block.ok.part holds41_60 0 1606 (by decide +kernel)))

theorem holds40_77 : Block.ok 8 data40_77 :=
  Block.pass (b := (Block.add (Block.part data41_58 3240 839) (Block.part data41_59 0 2488))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_58 3240 839 (by decide +kernel)) (Block.ok.part holds41_59 0 2488 (by decide +kernel)))

theorem holds40_76 : Block.ok 8 data40_76 :=
  Block.pass (b := (Block.add (Block.part data41_57 3909 170) (Block.part data41_58 0 3240))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_57 3909 170 (by decide +kernel)) (Block.ok.part holds41_58 0 3240 (by decide +kernel)))
