module

public import PeakReview.Proofs.Edge16S107.Part00027

/-! Terminal root 16. The kernel checks every transition on 145,037 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_92 : Block.ok 16 data19_92 :=
  Block.pass (b := (Block.add (Block.part data20_109 3377 642) (Block.add data20_110 (Block.part data20_111 0 75)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_109 3377 642 (by decide +kernel)) (Block.ok.add holds20_110 (Block.ok.part holds20_111 0 75 (by decide +kernel))))

theorem holds19_91 : Block.ok 16 data19_91 :=
  Block.pass (b := (Block.add (Block.part data20_108 2549 1469) (Block.part data20_109 0 3377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_108 2549 1469 (by decide +kernel)) (Block.ok.part holds20_109 0 3377 (by decide +kernel)))

theorem holds19_90 : Block.ok 16 data19_90 :=
  Block.pass (b := (Block.add (Block.part data20_107 1810 2208) (Block.part data20_108 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_107 1810 2208 (by decide +kernel)) (Block.ok.part holds20_108 0 2549 (by decide +kernel)))

theorem holds19_89 : Block.ok 16 data19_89 :=
  Block.pass (b := (Block.add (Block.part data20_106 1010 3009) (Block.part data20_107 0 1810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_106 1010 3009 (by decide +kernel)) (Block.ok.part holds20_107 0 1810 (by decide +kernel)))

theorem holds19_88 : Block.ok 16 data19_88 :=
  Block.pass (b := (Block.add (Block.part data20_105 237 3781) (Block.part data20_106 0 1010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_105 237 3781 (by decide +kernel)) (Block.ok.part holds20_106 0 1010 (by decide +kernel)))

theorem holds19_87 : Block.ok 16 data19_87 :=
  Block.pass (b := (Block.add (Block.part data20_103 3432 587) (Block.add data20_104 (Block.part data20_105 0 237)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_103 3432 587 (by decide +kernel)) (Block.ok.add holds20_104 (Block.ok.part holds20_105 0 237 (by decide +kernel))))

theorem holds19_86 : Block.ok 16 data19_86 :=
  Block.pass (b := (Block.add (Block.part data20_102 2718 1300) (Block.part data20_103 0 3432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_102 2718 1300 (by decide +kernel)) (Block.ok.part holds20_103 0 3432 (by decide +kernel)))

theorem holds19_85 : Block.ok 16 data19_85 :=
  Block.pass (b := (Block.add (Block.part data20_101 1873 2146) (Block.part data20_102 0 2718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_101 1873 2146 (by decide +kernel)) (Block.ok.part holds20_102 0 2718 (by decide +kernel)))

theorem holds19_84 : Block.ok 16 data19_84 :=
  Block.pass (b := (Block.add (Block.part data20_100 1082 2936) (Block.part data20_101 0 1873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_100 1082 2936 (by decide +kernel)) (Block.ok.part holds20_101 0 1873 (by decide +kernel)))

theorem holds19_83 : Block.ok 16 data19_83 :=
  Block.pass (b := (Block.add (Block.part data20_99 211 3807) (Block.part data20_100 0 1082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_99 211 3807 (by decide +kernel)) (Block.ok.part holds20_100 0 1082 (by decide +kernel)))

theorem holds19_82 : Block.ok 16 data19_82 :=
  Block.pass (b := (Block.add (Block.part data20_97 3400 618) (Block.add data20_98 (Block.part data20_99 0 211)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_97 3400 618 (by decide +kernel)) (Block.ok.add holds20_98 (Block.ok.part holds20_99 0 211 (by decide +kernel))))

theorem holds19_81 : Block.ok 16 data19_81 :=
  Block.pass (b := (Block.add (Block.part data20_96 2588 1430) (Block.part data20_97 0 3400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_96 2588 1430 (by decide +kernel)) (Block.ok.part holds20_97 0 3400 (by decide +kernel)))

theorem holds19_80 : Block.ok 16 data19_80 :=
  Block.pass (b := (Block.add (Block.part data20_95 1828 2191) (Block.part data20_96 0 2588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_95 1828 2191 (by decide +kernel)) (Block.ok.part holds20_96 0 2588 (by decide +kernel)))

theorem holds19_79 : Block.ok 16 data19_79 :=
  Block.pass (b := (Block.add (Block.part data20_94 988 3030) (Block.part data20_95 0 1828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_94 988 3030 (by decide +kernel)) (Block.ok.part holds20_95 0 1828 (by decide +kernel)))

theorem holds19_78 : Block.ok 16 data19_78 :=
  Block.pass (b := (Block.add (Block.part data20_93 117 3902) (Block.part data20_94 0 988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_93 117 3902 (by decide +kernel)) (Block.ok.part holds20_94 0 988 (by decide +kernel)))

theorem holds19_77 : Block.ok 16 data19_77 :=
  Block.pass (b := (Block.add (Block.part data20_91 3285 733) (Block.add data20_92 (Block.part data20_93 0 117)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_91 3285 733 (by decide +kernel)) (Block.ok.add holds20_92 (Block.ok.part holds20_93 0 117 (by decide +kernel))))

theorem holds19_76 : Block.ok 16 data19_76 :=
  Block.pass (b := (Block.add (Block.part data20_90 2242 1777) (Block.part data20_91 0 3285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_90 2242 1777 (by decide +kernel)) (Block.ok.part holds20_91 0 3285 (by decide +kernel)))

theorem holds19_75 : Block.ok 16 data19_75 :=
  Block.pass (b := (Block.add (Block.part data20_89 1052 2966) (Block.part data20_90 0 2242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_89 1052 2966 (by decide +kernel)) (Block.ok.part holds20_90 0 2242 (by decide +kernel)))

theorem holds19_74 : Block.ok 16 data19_74 :=
  Block.pass (b := (Block.add (Block.part data20_88 24 3994) (Block.part data20_89 0 1052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_88 24 3994 (by decide +kernel)) (Block.ok.part holds20_89 0 1052 (by decide +kernel)))

theorem holds19_73 : Block.ok 16 data19_73 :=
  Block.pass (b := (Block.add (Block.part data20_86 2946 1072) (Block.add data20_87 (Block.part data20_88 0 24)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_86 2946 1072 (by decide +kernel)) (Block.ok.add holds20_87 (Block.ok.part holds20_88 0 24 (by decide +kernel))))

theorem holds19_72 : Block.ok 16 data19_72 :=
  Block.pass (b := (Block.add (Block.part data20_85 1967 2052) (Block.part data20_86 0 2946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_85 1967 2052 (by decide +kernel)) (Block.ok.part holds20_86 0 2946 (by decide +kernel)))

theorem holds19_71 : Block.ok 16 data19_71 :=
  Block.pass (b := (Block.add (Block.part data20_84 955 3063) (Block.part data20_85 0 1967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_84 955 3063 (by decide +kernel)) (Block.ok.part holds20_85 0 1967 (by decide +kernel)))

theorem holds19_70 : Block.ok 16 data19_70 :=
  Block.pass (b := (Block.add (Block.part data20_82 3891 128) (Block.add data20_83 (Block.part data20_84 0 955)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_82 3891 128 (by decide +kernel)) (Block.ok.add holds20_83 (Block.ok.part holds20_84 0 955 (by decide +kernel))))

theorem holds19_69 : Block.ok 16 data19_69 :=
  Block.pass (b := (Block.add (Block.part data20_81 2817 1201) (Block.part data20_82 0 3891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_81 2817 1201 (by decide +kernel)) (Block.ok.part holds20_82 0 3891 (by decide +kernel)))

theorem holds19_68 : Block.ok 16 data19_68 :=
  Block.pass (b := (Block.add (Block.part data20_80 1752 2266) (Block.part data20_81 0 2817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_80 1752 2266 (by decide +kernel)) (Block.ok.part holds20_81 0 2817 (by decide +kernel)))

theorem holds19_67 : Block.ok 16 data19_67 :=
  Block.pass (b := (Block.add (Block.part data20_79 773 3246) (Block.part data20_80 0 1752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_79 773 3246 (by decide +kernel)) (Block.ok.part holds20_80 0 1752 (by decide +kernel)))

theorem holds19_66 : Block.ok 16 data19_66 :=
  Block.pass (b := (Block.add (Block.part data20_77 3808 211) (Block.add data20_78 (Block.part data20_79 0 773)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_77 3808 211 (by decide +kernel)) (Block.ok.add holds20_78 (Block.ok.part holds20_79 0 773 (by decide +kernel))))

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part data20_76 2832 1186) (Block.part data20_77 0 3808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_76 2832 1186 (by decide +kernel)) (Block.ok.part holds20_77 0 3808 (by decide +kernel)))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part data20_75 1838 2180) (Block.part data20_76 0 2832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_75 1838 2180 (by decide +kernel)) (Block.ok.part holds20_76 0 2832 (by decide +kernel)))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part data20_74 841 3178) (Block.part data20_75 0 1838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_74 841 3178 (by decide +kernel)) (Block.ok.part holds20_75 0 1838 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part data20_72 3985 33) (Block.add data20_73 (Block.part data20_74 0 841)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_72 3985 33 (by decide +kernel)) (Block.ok.add holds20_73 (Block.ok.part holds20_74 0 841 (by decide +kernel))))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_71 3177 842) (Block.part data20_72 0 3985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_71 3177 842 (by decide +kernel)) (Block.ok.part holds20_72 0 3985 (by decide +kernel)))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_70 2324 1694) (Block.part data20_71 0 3177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_70 2324 1694 (by decide +kernel)) (Block.ok.part holds20_71 0 3177 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_69 1425 2594) (Block.part data20_70 0 2324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_69 1425 2594 (by decide +kernel)) (Block.ok.part holds20_70 0 2324 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_68 397 3621) (Block.part data20_69 0 1425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_68 397 3621 (by decide +kernel)) (Block.ok.part holds20_69 0 1425 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_66 3476 543) (Block.add data20_67 (Block.part data20_68 0 397)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_66 3476 543 (by decide +kernel)) (Block.ok.add holds20_67 (Block.ok.part holds20_68 0 397 (by decide +kernel))))
