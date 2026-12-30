module

public import PeakReview.Proofs.Press8.Part00133

/-! Terminal root 8. The kernel checks every transition on 147,379 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds37_98 : Block.ok 8 data37_98 :=
  Block.pass (b := (Block.add (Block.part data38_99 484 3588) (Block.part data38_100 0 639))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_99 484 3588 (by decide +kernel)) (Block.ok.part holds38_100 0 639 (by decide +kernel)))

theorem holds37_97 : Block.ok 8 data37_97 :=
  Block.pass (b := (Block.add (Block.part data38_98 385 3688) (Block.part data38_99 0 484))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_98 385 3688 (by decide +kernel)) (Block.ok.part holds38_99 0 484 (by decide +kernel)))

theorem holds37_96 : Block.ok 8 data37_96 :=
  Block.pass (b := (Block.add (Block.part data38_97 310 3763) (Block.part data38_98 0 385))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_97 310 3763 (by decide +kernel)) (Block.ok.part holds38_98 0 385 (by decide +kernel)))

theorem holds37_95 : Block.ok 8 data37_95 :=
  Block.pass (b := (Block.add (Block.part data38_96 339 3733) (Block.part data38_97 0 310))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_96 339 3733 (by decide +kernel)) (Block.ok.part holds38_97 0 310 (by decide +kernel)))

theorem holds37_94 : Block.ok 8 data37_94 :=
  Block.pass (b := (Block.add (Block.part data38_95 275 3798) (Block.part data38_96 0 339))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_95 275 3798 (by decide +kernel)) (Block.ok.part holds38_96 0 339 (by decide +kernel)))

theorem holds37_93 : Block.ok 8 data37_93 :=
  Block.pass (b := (Block.add (Block.part data38_94 213 3859) (Block.part data38_95 0 275))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_94 213 3859 (by decide +kernel)) (Block.ok.part holds38_95 0 275 (by decide +kernel)))

theorem holds37_92 : Block.ok 8 data37_92 :=
  Block.pass (b := (Block.add (Block.part data38_93 147 3926) (Block.part data38_94 0 213))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_93 147 3926 (by decide +kernel)) (Block.ok.part holds38_94 0 213 (by decide +kernel)))

theorem holds37_91 : Block.ok 8 data37_91 :=
  Block.pass (b := (Block.add (Block.part data38_92 81 3992) (Block.part data38_93 0 147))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_92 81 3992 (by decide +kernel)) (Block.ok.part holds38_93 0 147 (by decide +kernel)))

theorem holds37_90 : Block.ok 8 data37_90 :=
  Block.pass (b := (Block.add (Block.part data38_91 211 3861) (Block.part data38_92 0 81))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_91 211 3861 (by decide +kernel)) (Block.ok.part holds38_92 0 81 (by decide +kernel)))

theorem holds37_89 : Block.ok 8 data37_89 :=
  Block.pass (b := (Block.add (Block.part data38_90 210 3863) (Block.part data38_91 0 211))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_90 210 3863 (by decide +kernel)) (Block.ok.part holds38_91 0 211 (by decide +kernel)))

theorem holds37_88 : Block.ok 8 data37_88 :=
  Block.pass (b := (Block.add (Block.part data38_89 233 3839) (Block.part data38_90 0 210))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_89 233 3839 (by decide +kernel)) (Block.ok.part holds38_90 0 210 (by decide +kernel)))

theorem holds37_87 : Block.ok 8 data37_87 :=
  Block.pass (b := (Block.add (Block.part data38_88 222 3851) (Block.part data38_89 0 233))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_88 222 3851 (by decide +kernel)) (Block.ok.part holds38_89 0 233 (by decide +kernel)))

theorem holds37_86 : Block.ok 8 data37_86 :=
  Block.pass (b := (Block.add (Block.part data38_87 62 4011) (Block.part data38_88 0 222))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_87 62 4011 (by decide +kernel)) (Block.ok.part holds38_88 0 222 (by decide +kernel)))

theorem holds37_85 : Block.ok 8 data37_85 :=
  Block.pass (b := (Block.add (Block.part data38_85 4041 32) (Block.add data38_86 (Block.part data38_87 0 62)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_85 4041 32 (by decide +kernel)) (Block.ok.add holds38_86 (Block.ok.part holds38_87 0 62 (by decide +kernel))))

theorem holds37_84 : Block.ok 8 data37_84 :=
  Block.pass (b := (Block.part data38_85 3 4038)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_85 3 4038 (by decide +kernel))

theorem holds37_83 : Block.ok 8 data37_83 :=
  Block.pass (b := (Block.add (Block.part data38_83 3960 113) (Block.add data38_84 (Block.part data38_85 0 3)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_83 3960 113 (by decide +kernel)) (Block.ok.add holds38_84 (Block.ok.part holds38_85 0 3 (by decide +kernel))))

theorem holds37_82 : Block.ok 8 data37_82 :=
  Block.pass (b := (Block.add (Block.part data38_82 3867 206) (Block.part data38_83 0 3960))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_82 3867 206 (by decide +kernel)) (Block.ok.part holds38_83 0 3960 (by decide +kernel)))

theorem holds37_81 : Block.ok 8 data37_81 :=
  Block.pass (b := (Block.add (Block.part data38_81 3705 367) (Block.part data38_82 0 3867))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_81 3705 367 (by decide +kernel)) (Block.ok.part holds38_82 0 3867 (by decide +kernel)))

theorem holds37_80 : Block.ok 8 data37_80 :=
  Block.pass (b := (Block.add (Block.part data38_80 3541 532) (Block.part data38_81 0 3705))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_80 3541 532 (by decide +kernel)) (Block.ok.part holds38_81 0 3705 (by decide +kernel)))

theorem holds37_79 : Block.ok 8 data37_79 :=
  Block.pass (b := (Block.add (Block.part data38_79 3354 718) (Block.part data38_80 0 3541))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_79 3354 718 (by decide +kernel)) (Block.ok.part holds38_80 0 3541 (by decide +kernel)))

theorem holds37_78 : Block.ok 8 data37_78 :=
  Block.pass (b := (Block.add (Block.part data38_78 3116 957) (Block.part data38_79 0 3354))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_78 3116 957 (by decide +kernel)) (Block.ok.part holds38_79 0 3354 (by decide +kernel)))

theorem holds37_77 : Block.ok 8 data37_77 :=
  Block.pass (b := (Block.add (Block.part data38_77 2884 1189) (Block.part data38_78 0 3116))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_77 2884 1189 (by decide +kernel)) (Block.ok.part holds38_78 0 3116 (by decide +kernel)))

theorem holds37_76 : Block.ok 8 data37_76 :=
  Block.pass (b := (Block.add (Block.part data38_76 2548 1524) (Block.part data38_77 0 2884))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_76 2548 1524 (by decide +kernel)) (Block.ok.part holds38_77 0 2884 (by decide +kernel)))

theorem holds37_75 : Block.ok 8 data37_75 :=
  Block.pass (b := (Block.add (Block.part data38_75 2363 1710) (Block.part data38_76 0 2548))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_75 2363 1710 (by decide +kernel)) (Block.ok.part holds38_76 0 2548 (by decide +kernel)))

theorem holds37_74 : Block.ok 8 data37_74 :=
  Block.pass (b := (Block.add (Block.part data38_74 2031 2042) (Block.part data38_75 0 2363))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_74 2031 2042 (by decide +kernel)) (Block.ok.part holds38_75 0 2363 (by decide +kernel)))

theorem holds37_73 : Block.ok 8 data37_73 :=
  Block.pass (b := (Block.add (Block.part data38_73 1914 2158) (Block.part data38_74 0 2031))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_73 1914 2158 (by decide +kernel)) (Block.ok.part holds38_74 0 2031 (by decide +kernel)))

theorem holds37_72 : Block.ok 8 data37_72 :=
  Block.pass (b := (Block.add (Block.part data38_72 1726 2347) (Block.part data38_73 0 1914))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_72 1726 2347 (by decide +kernel)) (Block.ok.part holds38_73 0 1914 (by decide +kernel)))

theorem holds37_71 : Block.ok 8 data37_71 :=
  Block.pass (b := (Block.add (Block.part data38_71 1726 2346) (Block.part data38_72 0 1726))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_71 1726 2346 (by decide +kernel)) (Block.ok.part holds38_72 0 1726 (by decide +kernel)))

theorem holds37_70 : Block.ok 8 data37_70 :=
  Block.pass (b := (Block.add (Block.part data38_70 1824 2249) (Block.part data38_71 0 1726))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_70 1824 2249 (by decide +kernel)) (Block.ok.part holds38_71 0 1726 (by decide +kernel)))

theorem holds37_69 : Block.ok 8 data37_69 :=
  Block.pass (b := (Block.add (Block.part data38_69 1716 2357) (Block.part data38_70 0 1824))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_69 1716 2357 (by decide +kernel)) (Block.ok.part holds38_70 0 1824 (by decide +kernel)))

theorem holds37_68 : Block.ok 8 data37_68 :=
  Block.pass (b := (Block.add (Block.part data38_68 1997 2075) (Block.part data38_69 0 1716))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_68 1997 2075 (by decide +kernel)) (Block.ok.part holds38_69 0 1716 (by decide +kernel)))

theorem holds37_67 : Block.ok 8 data37_67 :=
  Block.pass (b := (Block.add (Block.part data38_67 2250 1823) (Block.part data38_68 0 1997))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_67 2250 1823 (by decide +kernel)) (Block.ok.part holds38_68 0 1997 (by decide +kernel)))

theorem holds37_66 : Block.ok 8 data37_66 :=
  Block.pass (b := (Block.add (Block.part data38_66 2449 1623) (Block.part data38_67 0 2250))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_66 2449 1623 (by decide +kernel)) (Block.ok.part holds38_67 0 2250 (by decide +kernel)))

theorem holds37_65 : Block.ok 8 data37_65 :=
  Block.pass (b := (Block.add (Block.part data38_65 2532 1541) (Block.part data38_66 0 2449))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_65 2532 1541 (by decide +kernel)) (Block.ok.part holds38_66 0 2449 (by decide +kernel)))

theorem holds37_64 : Block.ok 8 data37_64 :=
  Block.pass (b := (Block.add (Block.part data38_64 2690 1383) (Block.part data38_65 0 2532))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_64 2690 1383 (by decide +kernel)) (Block.ok.part holds38_65 0 2532 (by decide +kernel)))

theorem holds37_63 : Block.ok 8 data37_63 :=
  Block.pass (b := (Block.add (Block.part data38_63 3003 1069) (Block.part data38_64 0 2690))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_63 3003 1069 (by decide +kernel)) (Block.ok.part holds38_64 0 2690 (by decide +kernel)))
