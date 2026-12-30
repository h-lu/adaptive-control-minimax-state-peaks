module

public import PeakReview.Proofs.Edge16S072.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,427 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S001.data0_2 2194 1831) (Block.part Edge16S072S001.data0_3 0 1707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S001.holds0_2 2194 1831 (by decide +kernel)) (Block.ok.part Edge16S072S001.holds0_3 0 1707 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S001.data0_1 2676 1349) (Block.part Edge16S072S001.data0_2 0 2194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S001.holds0_1 2676 1349 (by decide +kernel)) (Block.ok.part Edge16S072S001.holds0_2 0 2194 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S001.data0_0 3102 923) (Block.part Edge16S072S001.data0_1 0 2676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S001.holds0_0 3102 923 (by decide +kernel)) (Block.ok.part Edge16S072S001.holds0_1 0 2676 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S000.data0_11 3585 441) (Block.part Edge16S072S001.data0_0 0 3102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S000.holds0_11 3585 441 (by decide +kernel)) (Block.ok.part Edge16S072S001.holds0_0 0 3102 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.part Edge16S072S000.data0_11 310 3275)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S072S000.holds0_11 310 3275 (by decide +kernel))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S000.data0_10 1016 3009) (Block.part Edge16S072S000.data0_11 0 310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S000.holds0_10 1016 3009 (by decide +kernel)) (Block.ok.part Edge16S072S000.holds0_11 0 310 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S000.data0_9 1649 2376) (Block.part Edge16S072S000.data0_10 0 1016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S000.holds0_9 1649 2376 (by decide +kernel)) (Block.ok.part Edge16S072S000.holds0_10 0 1016 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S000.data0_8 2174 1851) (Block.part Edge16S072S000.data0_9 0 1649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S000.holds0_8 2174 1851 (by decide +kernel)) (Block.ok.part Edge16S072S000.holds0_9 0 1649 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S000.data0_7 2627 1398) (Block.part Edge16S072S000.data0_8 0 2174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S000.holds0_7 2627 1398 (by decide +kernel)) (Block.ok.part Edge16S072S000.holds0_8 0 2174 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S000.data0_6 3127 898) (Block.part Edge16S072S000.data0_7 0 2627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S000.holds0_6 3127 898 (by decide +kernel)) (Block.ok.part Edge16S072S000.holds0_7 0 2627 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S000.data0_5 3573 453) (Block.part Edge16S072S000.data0_6 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S000.holds0_5 3573 453 (by decide +kernel)) (Block.ok.part Edge16S072S000.holds0_6 0 3127 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.part Edge16S072S000.data0_5 95 3478)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S072S000.holds0_5 95 3478 (by decide +kernel))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S000.data0_4 756 3269) (Block.part Edge16S072S000.data0_5 0 95))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S000.holds0_4 756 3269 (by decide +kernel)) (Block.ok.part Edge16S072S000.holds0_5 0 95 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S000.data0_3 1550 2475) (Block.part Edge16S072S000.data0_4 0 756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S000.holds0_3 1550 2475 (by decide +kernel)) (Block.ok.part Edge16S072S000.holds0_4 0 756 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S000.data0_2 2321 1704) (Block.part Edge16S072S000.data0_3 0 1550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S000.holds0_2 2321 1704 (by decide +kernel)) (Block.ok.part Edge16S072S000.holds0_3 0 1550 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S000.data0_1 2891 1134) (Block.part Edge16S072S000.data0_2 0 2321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S000.holds0_1 2891 1134 (by decide +kernel)) (Block.ok.part Edge16S072S000.holds0_2 0 2321 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S000.data0_0 3387 638) (Block.part Edge16S072S000.data0_1 0 2891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S000.holds0_0 3387 638 (by decide +kernel)) (Block.ok.part Edge16S072S000.holds0_1 0 2891 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part Edge16S072S000.data0_0 0 3387)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S072S000.holds0_0 0 3387 (by decide +kernel))

theorem holds19_97 : Block.ok 16 data19_97 :=
  Block.pass (b := (Block.part data20_101 362 3657)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_101 362 3657 (by decide +kernel))

theorem holds19_96 : Block.ok 16 data19_96 :=
  Block.pass (b := (Block.add (Block.part data20_100 658 3361) (Block.part data20_101 0 362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_100 658 3361 (by decide +kernel)) (Block.ok.part holds20_101 0 362 (by decide +kernel)))

theorem holds19_95 : Block.ok 16 data19_95 :=
  Block.pass (b := (Block.add (Block.part data20_99 696 3323) (Block.part data20_100 0 658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_99 696 3323 (by decide +kernel)) (Block.ok.part holds20_100 0 658 (by decide +kernel)))

theorem holds19_94 : Block.ok 16 data19_94 :=
  Block.pass (b := (Block.add (Block.part data20_98 607 3412) (Block.part data20_99 0 696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_98 607 3412 (by decide +kernel)) (Block.ok.part holds20_99 0 696 (by decide +kernel)))

theorem holds19_93 : Block.ok 16 data19_93 :=
  Block.pass (b := (Block.add (Block.part data20_97 556 3463) (Block.part data20_98 0 607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_97 556 3463 (by decide +kernel)) (Block.ok.part holds20_98 0 607 (by decide +kernel)))

theorem holds19_92 : Block.ok 16 data19_92 :=
  Block.pass (b := (Block.add (Block.part data20_96 588 3431) (Block.part data20_97 0 556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_96 588 3431 (by decide +kernel)) (Block.ok.part holds20_97 0 556 (by decide +kernel)))

theorem holds19_91 : Block.ok 16 data19_91 :=
  Block.pass (b := (Block.add (Block.part data20_95 538 3481) (Block.part data20_96 0 588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_95 538 3481 (by decide +kernel)) (Block.ok.part holds20_96 0 588 (by decide +kernel)))

theorem holds19_90 : Block.ok 16 data19_90 :=
  Block.pass (b := (Block.add (Block.part data20_94 460 3559) (Block.part data20_95 0 538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_94 460 3559 (by decide +kernel)) (Block.ok.part holds20_95 0 538 (by decide +kernel)))

theorem holds19_89 : Block.ok 16 data19_89 :=
  Block.pass (b := (Block.add (Block.part data20_93 381 3638) (Block.part data20_94 0 460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_93 381 3638 (by decide +kernel)) (Block.ok.part holds20_94 0 460 (by decide +kernel)))

theorem holds19_88 : Block.ok 16 data19_88 :=
  Block.pass (b := (Block.add (Block.part data20_92 288 3731) (Block.part data20_93 0 381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_92 288 3731 (by decide +kernel)) (Block.ok.part holds20_93 0 381 (by decide +kernel)))

theorem holds19_87 : Block.ok 16 data19_87 :=
  Block.pass (b := (Block.add (Block.part data20_90 3991 28) (Block.add data20_91 (Block.part data20_92 0 288)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_90 3991 28 (by decide +kernel)) (Block.ok.add holds20_91 (Block.ok.part holds20_92 0 288 (by decide +kernel))))

theorem holds19_86 : Block.ok 16 data19_86 :=
  Block.pass (b := (Block.add (Block.part data20_89 3764 255) (Block.part data20_90 0 3991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_89 3764 255 (by decide +kernel)) (Block.ok.part holds20_90 0 3991 (by decide +kernel)))

theorem holds19_85 : Block.ok 16 data19_85 :=
  Block.pass (b := (Block.add (Block.part data20_88 3491 528) (Block.part data20_89 0 3764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_88 3491 528 (by decide +kernel)) (Block.ok.part holds20_89 0 3764 (by decide +kernel)))

theorem holds19_84 : Block.ok 16 data19_84 :=
  Block.pass (b := (Block.add (Block.part data20_87 3244 775) (Block.part data20_88 0 3491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_87 3244 775 (by decide +kernel)) (Block.ok.part holds20_88 0 3491 (by decide +kernel)))

theorem holds19_83 : Block.ok 16 data19_83 :=
  Block.pass (b := (Block.add (Block.part data20_86 2970 1049) (Block.part data20_87 0 3244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_86 2970 1049 (by decide +kernel)) (Block.ok.part holds20_87 0 3244 (by decide +kernel)))

theorem holds19_82 : Block.ok 16 data19_82 :=
  Block.pass (b := (Block.add (Block.part data20_85 2581 1437) (Block.part data20_86 0 2970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_85 2581 1437 (by decide +kernel)) (Block.ok.part holds20_86 0 2970 (by decide +kernel)))

theorem holds19_81 : Block.ok 16 data19_81 :=
  Block.pass (b := (Block.add (Block.part data20_84 2296 1723) (Block.part data20_85 0 2581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_84 2296 1723 (by decide +kernel)) (Block.ok.part holds20_85 0 2581 (by decide +kernel)))

theorem holds19_80 : Block.ok 16 data19_80 :=
  Block.pass (b := (Block.add (Block.part data20_83 1957 2062) (Block.part data20_84 0 2296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_83 1957 2062 (by decide +kernel)) (Block.ok.part holds20_84 0 2296 (by decide +kernel)))

theorem holds19_79 : Block.ok 16 data19_79 :=
  Block.pass (b := (Block.add (Block.part data20_82 1867 2152) (Block.part data20_83 0 1957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_82 1867 2152 (by decide +kernel)) (Block.ok.part holds20_83 0 1957 (by decide +kernel)))

theorem holds19_78 : Block.ok 16 data19_78 :=
  Block.pass (b := (Block.add (Block.part data20_81 1800 2219) (Block.part data20_82 0 1867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_81 1800 2219 (by decide +kernel)) (Block.ok.part holds20_82 0 1867 (by decide +kernel)))

theorem holds19_77 : Block.ok 16 data19_77 :=
  Block.pass (b := (Block.add (Block.part data20_80 1529 2490) (Block.part data20_81 0 1800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_80 1529 2490 (by decide +kernel)) (Block.ok.part holds20_81 0 1800 (by decide +kernel)))

theorem holds19_76 : Block.ok 16 data19_76 :=
  Block.pass (b := (Block.add (Block.part data20_79 1260 2759) (Block.part data20_80 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_79 1260 2759 (by decide +kernel)) (Block.ok.part holds20_80 0 1529 (by decide +kernel)))

theorem holds19_75 : Block.ok 16 data19_75 :=
  Block.pass (b := (Block.add (Block.part data20_78 953 3066) (Block.part data20_79 0 1260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_78 953 3066 (by decide +kernel)) (Block.ok.part holds20_79 0 1260 (by decide +kernel)))

theorem holds19_74 : Block.ok 16 data19_74 :=
  Block.pass (b := (Block.add (Block.part data20_77 778 3241) (Block.part data20_78 0 953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_77 778 3241 (by decide +kernel)) (Block.ok.part holds20_78 0 953 (by decide +kernel)))
