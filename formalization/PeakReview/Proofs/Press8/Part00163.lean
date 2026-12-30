module

public import PeakReview.Proofs.Press8.Part00157

/-! Terminal root 8. The kernel checks every transition on 146,457 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds36_90 : Block.ok 8 data36_90 :=
  Block.pass (b := (Block.add (Block.part data37_100 3907 187) (Block.add data37_101 (Block.part data37_102 0 581)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_100 3907 187 (by decide +kernel)) (Block.ok.add holds37_101 (Block.ok.part holds37_102 0 581 (by decide +kernel))))

theorem holds36_89 : Block.ok 8 data36_89 :=
  Block.pass (b := (Block.add (Block.part data37_99 3202 891) (Block.part data37_100 0 3907))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_99 3202 891 (by decide +kernel)) (Block.ok.part holds37_100 0 3907 (by decide +kernel)))

theorem holds36_88 : Block.ok 8 data36_88 :=
  Block.pass (b := (Block.add (Block.part data37_98 2732 1362) (Block.part data37_99 0 3202))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_98 2732 1362 (by decide +kernel)) (Block.ok.part holds37_99 0 3202 (by decide +kernel)))

theorem holds36_87 : Block.ok 8 data36_87 :=
  Block.pass (b := (Block.add (Block.part data37_97 2072 2022) (Block.part data37_98 0 2732))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_97 2072 2022 (by decide +kernel)) (Block.ok.part holds37_98 0 2732 (by decide +kernel)))

theorem holds36_86 : Block.ok 8 data36_86 :=
  Block.pass (b := (Block.add (Block.part data37_96 1319 2775) (Block.part data37_97 0 2072))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_96 1319 2775 (by decide +kernel)) (Block.ok.part holds37_97 0 2072 (by decide +kernel)))

theorem holds36_85 : Block.ok 8 data36_85 :=
  Block.pass (b := (Block.add (Block.part data37_95 554 3540) (Block.part data37_96 0 1319))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_95 554 3540 (by decide +kernel)) (Block.ok.part holds37_96 0 1319 (by decide +kernel)))

theorem holds36_84 : Block.ok 8 data36_84 :=
  Block.pass (b := (Block.add (Block.part data37_93 3954 140) (Block.add data37_94 (Block.part data37_95 0 554)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_93 3954 140 (by decide +kernel)) (Block.ok.add holds37_94 (Block.ok.part holds37_95 0 554 (by decide +kernel))))

theorem holds36_83 : Block.ok 8 data36_83 :=
  Block.pass (b := (Block.add (Block.part data37_92 3184 909) (Block.part data37_93 0 3954))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_92 3184 909 (by decide +kernel)) (Block.ok.part holds37_93 0 3954 (by decide +kernel)))

theorem holds36_82 : Block.ok 8 data36_82 :=
  Block.pass (b := (Block.add (Block.part data37_91 2635 1459) (Block.part data37_92 0 3184))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_91 2635 1459 (by decide +kernel)) (Block.ok.part holds37_92 0 3184 (by decide +kernel)))

theorem holds36_81 : Block.ok 8 data36_81 :=
  Block.pass (b := (Block.add (Block.part data37_90 2053 2041) (Block.part data37_91 0 2635))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_90 2053 2041 (by decide +kernel)) (Block.ok.part holds37_91 0 2635 (by decide +kernel)))

theorem holds36_80 : Block.ok 8 data36_80 :=
  Block.pass (b := (Block.add (Block.part data37_89 1452 2642) (Block.part data37_90 0 2053))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_89 1452 2642 (by decide +kernel)) (Block.ok.part holds37_90 0 2053 (by decide +kernel)))

theorem holds36_79 : Block.ok 8 data36_79 :=
  Block.pass (b := (Block.add (Block.part data37_88 982 3112) (Block.part data37_89 0 1452))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_88 982 3112 (by decide +kernel)) (Block.ok.part holds37_89 0 1452 (by decide +kernel)))

theorem holds36_78 : Block.ok 8 data36_78 :=
  Block.pass (b := (Block.add (Block.part data37_87 542 3552) (Block.part data37_88 0 982))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_87 542 3552 (by decide +kernel)) (Block.ok.part holds37_88 0 982 (by decide +kernel)))

theorem holds36_77 : Block.ok 8 data36_77 :=
  Block.pass (b := (Block.add (Block.part data37_86 68 4026) (Block.part data37_87 0 542))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_86 68 4026 (by decide +kernel)) (Block.ok.part holds37_87 0 542 (by decide +kernel)))

theorem holds36_76 : Block.ok 8 data36_76 :=
  Block.pass (b := (Block.add (Block.part data37_84 3526 568) (Block.add data37_85 (Block.part data37_86 0 68)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_84 3526 568 (by decide +kernel)) (Block.ok.add holds37_85 (Block.ok.part holds37_86 0 68 (by decide +kernel))))

theorem holds36_75 : Block.ok 8 data36_75 :=
  Block.pass (b := (Block.add (Block.part data37_83 3064 1030) (Block.part data37_84 0 3526))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_83 3064 1030 (by decide +kernel)) (Block.ok.part holds37_84 0 3526 (by decide +kernel)))

theorem holds36_74 : Block.ok 8 data36_74 :=
  Block.pass (b := (Block.add (Block.part data37_82 2476 1618) (Block.part data37_83 0 3064))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_82 2476 1618 (by decide +kernel)) (Block.ok.part holds37_83 0 3064 (by decide +kernel)))

theorem holds36_73 : Block.ok 8 data36_73 :=
  Block.pass (b := (Block.add (Block.part data37_81 1955 2139) (Block.part data37_82 0 2476))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_81 1955 2139 (by decide +kernel)) (Block.ok.part holds37_82 0 2476 (by decide +kernel)))

theorem holds36_72 : Block.ok 8 data36_72 :=
  Block.pass (b := (Block.add (Block.part data37_80 1418 2676) (Block.part data37_81 0 1955))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_80 1418 2676 (by decide +kernel)) (Block.ok.part holds37_81 0 1955 (by decide +kernel)))

theorem holds36_71 : Block.ok 8 data36_71 :=
  Block.pass (b := (Block.add (Block.part data37_79 891 3203) (Block.part data37_80 0 1418))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_79 891 3203 (by decide +kernel)) (Block.ok.part holds37_80 0 1418 (by decide +kernel)))

theorem holds36_70 : Block.ok 8 data36_70 :=
  Block.pass (b := (Block.add (Block.part data37_78 189 3904) (Block.part data37_79 0 891))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_78 189 3904 (by decide +kernel)) (Block.ok.part holds37_79 0 891 (by decide +kernel)))

theorem holds36_69 : Block.ok 8 data36_69 :=
  Block.pass (b := (Block.add (Block.part data37_76 3404 690) (Block.add data37_77 (Block.part data37_78 0 189)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_76 3404 690 (by decide +kernel)) (Block.ok.add holds37_77 (Block.ok.part holds37_78 0 189 (by decide +kernel))))

theorem holds36_68 : Block.ok 8 data36_68 :=
  Block.pass (b := (Block.add (Block.part data37_75 2455 1639) (Block.part data37_76 0 3404))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_75 2455 1639 (by decide +kernel)) (Block.ok.part holds37_76 0 3404 (by decide +kernel)))

theorem holds36_67 : Block.ok 8 data36_67 :=
  Block.pass (b := (Block.add (Block.part data37_74 1572 2522) (Block.part data37_75 0 2455))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_74 1572 2522 (by decide +kernel)) (Block.ok.part holds37_75 0 2455 (by decide +kernel)))

theorem holds36_66 : Block.ok 8 data36_66 :=
  Block.pass (b := (Block.add (Block.part data37_73 758 3336) (Block.part data37_74 0 1572))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_73 758 3336 (by decide +kernel)) (Block.ok.part holds37_74 0 1572 (by decide +kernel)))

theorem holds36_65 : Block.ok 8 data36_65 :=
  Block.pass (b := (Block.add (Block.part data37_72 16 4078) (Block.part data37_73 0 758))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_72 16 4078 (by decide +kernel)) (Block.ok.part holds37_73 0 758 (by decide +kernel)))

theorem holds36_64 : Block.ok 8 data36_64 :=
  Block.pass (b := (Block.add (Block.part data37_70 3593 500) (Block.add data37_71 (Block.part data37_72 0 16)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_70 3593 500 (by decide +kernel)) (Block.ok.add holds37_71 (Block.ok.part holds37_72 0 16 (by decide +kernel))))

theorem holds36_63 : Block.ok 8 data36_63 :=
  Block.pass (b := (Block.add (Block.part data37_69 3038 1056) (Block.part data37_70 0 3593))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_69 3038 1056 (by decide +kernel)) (Block.ok.part holds37_70 0 3593 (by decide +kernel)))

theorem holds36_62 : Block.ok 8 data36_62 :=
  Block.pass (b := (Block.add (Block.part data37_68 2555 1539) (Block.part data37_69 0 3038))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_68 2555 1539 (by decide +kernel)) (Block.ok.part holds37_69 0 3038 (by decide +kernel)))

theorem holds36_61 : Block.ok 8 data36_61 :=
  Block.pass (b := (Block.add (Block.part data37_67 2309 1785) (Block.part data37_68 0 2555))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_67 2309 1785 (by decide +kernel)) (Block.ok.part holds37_68 0 2555 (by decide +kernel)))

theorem holds36_60 : Block.ok 8 data36_60 :=
  Block.pass (b := (Block.add (Block.part data37_66 2121 1973) (Block.part data37_67 0 2309))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_66 2121 1973 (by decide +kernel)) (Block.ok.part holds37_67 0 2309 (by decide +kernel)))

theorem holds36_59 : Block.ok 8 data36_59 :=
  Block.pass (b := (Block.add (Block.part data37_65 1744 2350) (Block.part data37_66 0 2121))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_65 1744 2350 (by decide +kernel)) (Block.ok.part holds37_66 0 2121 (by decide +kernel)))

theorem holds36_58 : Block.ok 8 data36_58 :=
  Block.pass (b := (Block.add (Block.part data37_64 1433 2661) (Block.part data37_65 0 1744))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_64 1433 2661 (by decide +kernel)) (Block.ok.part holds37_65 0 1744 (by decide +kernel)))

theorem holds36_57 : Block.ok 8 data36_57 :=
  Block.pass (b := (Block.add (Block.part data37_63 1267 2826) (Block.part data37_64 0 1433))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_63 1267 2826 (by decide +kernel)) (Block.ok.part holds37_64 0 1433 (by decide +kernel)))

theorem holds36_56 : Block.ok 8 data36_56 :=
  Block.pass (b := (Block.add (Block.part data37_62 982 3112) (Block.part data37_63 0 1267))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_62 982 3112 (by decide +kernel)) (Block.ok.part holds37_63 0 1267 (by decide +kernel)))

theorem holds36_55 : Block.ok 8 data36_55 :=
  Block.pass (b := (Block.add (Block.part data37_61 787 3307) (Block.part data37_62 0 982))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_61 787 3307 (by decide +kernel)) (Block.ok.part holds37_62 0 982 (by decide +kernel)))
