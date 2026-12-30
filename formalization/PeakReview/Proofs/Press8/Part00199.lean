module

public import PeakReview.Proofs.Press8.Part00193

/-! Terminal root 8. The kernel checks every transition on 146,267 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds34_89 : Block.ok 8 data34_89 :=
  Block.pass (b := (Block.add (Block.part data35_104 808 3261) (Block.part data35_105 0 1203))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_104 808 3261 (by decide +kernel)) (Block.ok.part holds35_105 0 1203 (by decide +kernel)))

theorem holds34_88 : Block.ok 8 data34_88 :=
  Block.pass (b := (Block.add (Block.part data35_103 145 3924) (Block.part data35_104 0 808))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_103 145 3924 (by decide +kernel)) (Block.ok.part holds35_104 0 808 (by decide +kernel)))

theorem holds34_87 : Block.ok 8 data34_87 :=
  Block.pass (b := (Block.add (Block.part data35_101 3479 590) (Block.add data35_102 (Block.part data35_103 0 145)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_101 3479 590 (by decide +kernel)) (Block.ok.add holds35_102 (Block.ok.part holds35_103 0 145 (by decide +kernel))))

theorem holds34_86 : Block.ok 8 data34_86 :=
  Block.pass (b := (Block.add (Block.part data35_100 2705 1364) (Block.part data35_101 0 3479))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_100 2705 1364 (by decide +kernel)) (Block.ok.part holds35_101 0 3479 (by decide +kernel)))

theorem holds34_85 : Block.ok 8 data34_85 :=
  Block.pass (b := (Block.add (Block.part data35_99 1961 2108) (Block.part data35_100 0 2705))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_99 1961 2108 (by decide +kernel)) (Block.ok.part holds35_100 0 2705 (by decide +kernel)))

theorem holds34_84 : Block.ok 8 data34_84 :=
  Block.pass (b := (Block.add (Block.part data35_98 1235 2834) (Block.part data35_99 0 1961))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_98 1235 2834 (by decide +kernel)) (Block.ok.part holds35_99 0 1961 (by decide +kernel)))

theorem holds34_83 : Block.ok 8 data34_83 :=
  Block.pass (b := (Block.add (Block.part data35_97 469 3600) (Block.part data35_98 0 1235))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_97 469 3600 (by decide +kernel)) (Block.ok.part holds35_98 0 1235 (by decide +kernel)))

theorem holds34_82 : Block.ok 8 data34_82 :=
  Block.pass (b := (Block.add (Block.part data35_95 3902 167) (Block.add data35_96 (Block.part data35_97 0 469)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_95 3902 167 (by decide +kernel)) (Block.ok.add holds35_96 (Block.ok.part holds35_97 0 469 (by decide +kernel))))

theorem holds34_81 : Block.ok 8 data34_81 :=
  Block.pass (b := (Block.add (Block.part data35_94 3118 951) (Block.part data35_95 0 3902))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_94 3118 951 (by decide +kernel)) (Block.ok.part holds35_95 0 3902 (by decide +kernel)))

theorem holds34_80 : Block.ok 8 data34_80 :=
  Block.pass (b := (Block.add (Block.part data35_93 2363 1706) (Block.part data35_94 0 3118))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_93 2363 1706 (by decide +kernel)) (Block.ok.part holds35_94 0 3118 (by decide +kernel)))

theorem holds34_79 : Block.ok 8 data34_79 :=
  Block.pass (b := (Block.add (Block.part data35_92 1691 2378) (Block.part data35_93 0 2363))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_92 1691 2378 (by decide +kernel)) (Block.ok.part holds35_93 0 2363 (by decide +kernel)))

theorem holds34_78 : Block.ok 8 data34_78 :=
  Block.pass (b := (Block.add (Block.part data35_91 896 3173) (Block.part data35_92 0 1691))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_91 896 3173 (by decide +kernel)) (Block.ok.part holds35_92 0 1691 (by decide +kernel)))

theorem holds34_77 : Block.ok 8 data34_77 :=
  Block.pass (b := (Block.add (Block.part data35_90 15 4054) (Block.part data35_91 0 896))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_90 15 4054 (by decide +kernel)) (Block.ok.part holds35_91 0 896 (by decide +kernel)))

theorem holds34_76 : Block.ok 8 data34_76 :=
  Block.pass (b := (Block.add (Block.part data35_88 3221 848) (Block.add data35_89 (Block.part data35_90 0 15)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_88 3221 848 (by decide +kernel)) (Block.ok.add holds35_89 (Block.ok.part holds35_90 0 15 (by decide +kernel))))

theorem holds34_75 : Block.ok 8 data34_75 :=
  Block.pass (b := (Block.add (Block.part data35_87 2323 1745) (Block.part data35_88 0 3221))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_87 2323 1745 (by decide +kernel)) (Block.ok.part holds35_88 0 3221 (by decide +kernel)))

theorem holds34_74 : Block.ok 8 data34_74 :=
  Block.pass (b := (Block.add (Block.part data35_86 1415 2654) (Block.part data35_87 0 2323))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_86 1415 2654 (by decide +kernel)) (Block.ok.part holds35_87 0 2323 (by decide +kernel)))

theorem holds34_73 : Block.ok 8 data34_73 :=
  Block.pass (b := (Block.add (Block.part data35_85 592 3477) (Block.part data35_86 0 1415))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_85 592 3477 (by decide +kernel)) (Block.ok.part holds35_86 0 1415 (by decide +kernel)))

theorem holds34_72 : Block.ok 8 data34_72 :=
  Block.pass (b := (Block.add (Block.part data35_83 3831 238) (Block.add data35_84 (Block.part data35_85 0 592)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_83 3831 238 (by decide +kernel)) (Block.ok.add holds35_84 (Block.ok.part holds35_85 0 592 (by decide +kernel))))

theorem holds34_71 : Block.ok 8 data34_71 :=
  Block.pass (b := (Block.add (Block.part data35_82 3062 1007) (Block.part data35_83 0 3831))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_82 3062 1007 (by decide +kernel)) (Block.ok.part holds35_83 0 3831 (by decide +kernel)))

theorem holds34_70 : Block.ok 8 data34_70 :=
  Block.pass (b := (Block.add (Block.part data35_81 2332 1737) (Block.part data35_82 0 3062))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_81 2332 1737 (by decide +kernel)) (Block.ok.part holds35_82 0 3062 (by decide +kernel)))

theorem holds34_69 : Block.ok 8 data34_69 :=
  Block.pass (b := (Block.add (Block.part data35_80 1590 2479) (Block.part data35_81 0 2332))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_80 1590 2479 (by decide +kernel)) (Block.ok.part holds35_81 0 2332 (by decide +kernel)))

theorem holds34_68 : Block.ok 8 data34_68 :=
  Block.pass (b := (Block.add (Block.part data35_79 832 3237) (Block.part data35_80 0 1590))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_79 832 3237 (by decide +kernel)) (Block.ok.part holds35_80 0 1590 (by decide +kernel)))

theorem holds34_67 : Block.ok 8 data34_67 :=
  Block.pass (b := (Block.add (Block.part data35_77 4068 1) (Block.add data35_78 (Block.part data35_79 0 832)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_77 4068 1 (by decide +kernel)) (Block.ok.add holds35_78 (Block.ok.part holds35_79 0 832 (by decide +kernel))))

theorem holds34_66 : Block.ok 8 data34_66 :=
  Block.pass (b := (Block.add (Block.part data35_76 3345 724) (Block.part data35_77 0 4068))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_76 3345 724 (by decide +kernel)) (Block.ok.part holds35_77 0 4068 (by decide +kernel)))

theorem holds34_65 : Block.ok 8 data34_65 :=
  Block.pass (b := (Block.add (Block.part data35_75 2620 1449) (Block.part data35_76 0 3345))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_75 2620 1449 (by decide +kernel)) (Block.ok.part holds35_76 0 3345 (by decide +kernel)))

theorem holds34_64 : Block.ok 8 data34_64 :=
  Block.pass (b := (Block.add (Block.part data35_74 1914 2155) (Block.part data35_75 0 2620))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_74 1914 2155 (by decide +kernel)) (Block.ok.part holds35_75 0 2620 (by decide +kernel)))

theorem holds34_63 : Block.ok 8 data34_63 :=
  Block.pass (b := (Block.add (Block.part data35_73 1118 2951) (Block.part data35_74 0 1914))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_73 1118 2951 (by decide +kernel)) (Block.ok.part holds35_74 0 1914 (by decide +kernel)))

theorem holds34_62 : Block.ok 8 data34_62 :=
  Block.pass (b := (Block.add (Block.part data35_72 324 3745) (Block.part data35_73 0 1118))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_72 324 3745 (by decide +kernel)) (Block.ok.part holds35_73 0 1118 (by decide +kernel)))

theorem holds34_61 : Block.ok 8 data34_61 :=
  Block.pass (b := (Block.add (Block.part data35_70 3598 471) (Block.add data35_71 (Block.part data35_72 0 324)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_70 3598 471 (by decide +kernel)) (Block.ok.add holds35_71 (Block.ok.part holds35_72 0 324 (by decide +kernel))))

theorem holds34_60 : Block.ok 8 data34_60 :=
  Block.pass (b := (Block.add (Block.part data35_69 2707 1362) (Block.part data35_70 0 3598))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_69 2707 1362 (by decide +kernel)) (Block.ok.part holds35_70 0 3598 (by decide +kernel)))

theorem holds34_59 : Block.ok 8 data34_59 :=
  Block.pass (b := (Block.add (Block.part data35_68 1924 2145) (Block.part data35_69 0 2707))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_68 1924 2145 (by decide +kernel)) (Block.ok.part holds35_69 0 2707 (by decide +kernel)))

theorem holds34_58 : Block.ok 8 data34_58 :=
  Block.pass (b := (Block.add (Block.part data35_67 1152 2917) (Block.part data35_68 0 1924))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_67 1152 2917 (by decide +kernel)) (Block.ok.part holds35_68 0 1924 (by decide +kernel)))

theorem holds34_57 : Block.ok 8 data34_57 :=
  Block.pass (b := (Block.add (Block.part data35_66 445 3624) (Block.part data35_67 0 1152))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_66 445 3624 (by decide +kernel)) (Block.ok.part holds35_67 0 1152 (by decide +kernel)))

theorem holds34_56 : Block.ok 8 data34_56 :=
  Block.pass (b := (Block.add (Block.part data35_64 3756 313) (Block.add data35_65 (Block.part data35_66 0 445)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_64 3756 313 (by decide +kernel)) (Block.ok.add holds35_65 (Block.ok.part holds35_66 0 445 (by decide +kernel))))

theorem holds34_55 : Block.ok 8 data34_55 :=
  Block.pass (b := (Block.add (Block.part data35_63 3100 969) (Block.part data35_64 0 3756))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_63 3100 969 (by decide +kernel)) (Block.ok.part holds35_64 0 3756 (by decide +kernel)))

theorem holds34_54 : Block.ok 8 data34_54 :=
  Block.pass (b := (Block.add (Block.part data35_62 2365 1704) (Block.part data35_63 0 3100))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_62 2365 1704 (by decide +kernel)) (Block.ok.part holds35_63 0 3100 (by decide +kernel)))
