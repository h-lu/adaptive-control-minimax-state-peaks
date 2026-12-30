module

public import PeakReview.Proofs.Edge16S072.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,051 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_30 3266 753) (Block.part data20_31 0 3629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 3266 753 (by decide +kernel)) (Block.ok.part holds20_31 0 3629 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_29 2854 1165) (Block.part data20_30 0 3266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 2854 1165 (by decide +kernel)) (Block.ok.part holds20_30 0 3266 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_28 2466 1553) (Block.part data20_29 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 2466 1553 (by decide +kernel)) (Block.ok.part holds20_29 0 2854 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_27 2113 1906) (Block.part data20_28 0 2466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 2113 1906 (by decide +kernel)) (Block.ok.part holds20_28 0 2466 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_26 2037 1982) (Block.part data20_27 0 2113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 2037 1982 (by decide +kernel)) (Block.ok.part holds20_27 0 2113 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_25 2065 1954) (Block.part data20_26 0 2037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 2065 1954 (by decide +kernel)) (Block.ok.part holds20_26 0 2037 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_24 2214 1805) (Block.part data20_25 0 2065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 2214 1805 (by decide +kernel)) (Block.ok.part holds20_25 0 2065 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_23 2325 1694) (Block.part data20_24 0 2214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 2325 1694 (by decide +kernel)) (Block.ok.part holds20_24 0 2214 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_22 2403 1616) (Block.part data20_23 0 2325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 2403 1616 (by decide +kernel)) (Block.ok.part holds20_23 0 2325 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_21 2414 1605) (Block.part data20_22 0 2403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 2414 1605 (by decide +kernel)) (Block.ok.part holds20_22 0 2403 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_20 2396 1623) (Block.part data20_21 0 2414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 2396 1623 (by decide +kernel)) (Block.ok.part holds20_21 0 2414 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_19 2361 1658) (Block.part data20_20 0 2396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 2361 1658 (by decide +kernel)) (Block.ok.part holds20_20 0 2396 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_18 2372 1647) (Block.part data20_19 0 2361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 2372 1647 (by decide +kernel)) (Block.ok.part holds20_19 0 2361 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_17 2514 1504) (Block.part data20_18 0 2372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 2514 1504 (by decide +kernel)) (Block.ok.part holds20_18 0 2372 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_16 2596 1423) (Block.part data20_17 0 2514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2596 1423 (by decide +kernel)) (Block.ok.part holds20_17 0 2514 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_15 2624 1395) (Block.part data20_16 0 2596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2624 1395 (by decide +kernel)) (Block.ok.part holds20_16 0 2596 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_14 2639 1380) (Block.part data20_15 0 2624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2639 1380 (by decide +kernel)) (Block.ok.part holds20_15 0 2624 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_13 2702 1317) (Block.part data20_14 0 2639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2702 1317 (by decide +kernel)) (Block.ok.part holds20_14 0 2639 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_12 2865 1154) (Block.part data20_13 0 2702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2865 1154 (by decide +kernel)) (Block.ok.part holds20_13 0 2702 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_11 3016 1003) (Block.part data20_12 0 2865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3016 1003 (by decide +kernel)) (Block.ok.part holds20_12 0 2865 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_10 3097 922) (Block.part data20_11 0 3016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3097 922 (by decide +kernel)) (Block.ok.part holds20_11 0 3016 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_9 3183 836) (Block.part data20_10 0 3097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3183 836 (by decide +kernel)) (Block.ok.part holds20_10 0 3097 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 3260 759) (Block.part data20_9 0 3183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3260 759 (by decide +kernel)) (Block.ok.part holds20_9 0 3183 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 3205 814) (Block.part data20_8 0 3260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 3205 814 (by decide +kernel)) (Block.ok.part holds20_8 0 3260 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 3181 838) (Block.part data20_7 0 3205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3181 838 (by decide +kernel)) (Block.ok.part holds20_7 0 3205 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 3227 792) (Block.part data20_6 0 3181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3227 792 (by decide +kernel)) (Block.ok.part holds20_6 0 3181 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 3387 632) (Block.part data20_5 0 3227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3387 632 (by decide +kernel)) (Block.ok.part holds20_5 0 3227 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 3595 424) (Block.part data20_4 0 3387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3595 424 (by decide +kernel)) (Block.ok.part holds20_4 0 3387 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 3781 238) (Block.part data20_3 0 3595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3781 238 (by decide +kernel)) (Block.ok.part holds20_3 0 3595 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3895 124) (Block.part data20_2 0 3781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3895 124 (by decide +kernel)) (Block.ok.part holds20_2 0 3781 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3997 21) (Block.part data20_1 0 3895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3997 21 (by decide +kernel)) (Block.ok.part holds20_1 0 3895 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3997)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3997 (by decide +kernel))

theorem holds18_83 : Block.ok 16 data18_83 :=
  Block.pass (b := (Block.add (Block.part data19_96 3307 697) data19_97)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_96 3307 697 (by decide +kernel)) holds19_97)

theorem holds18_82 : Block.ok 16 data18_82 :=
  Block.pass (b := (Block.add (Block.part data19_95 2519 1484) (Block.part data19_96 0 3307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_95 2519 1484 (by decide +kernel)) (Block.ok.part holds19_96 0 3307 (by decide +kernel)))

theorem holds18_81 : Block.ok 16 data18_81 :=
  Block.pass (b := (Block.add (Block.part data19_94 1606 2398) (Block.part data19_95 0 2519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_94 1606 2398 (by decide +kernel)) (Block.ok.part holds19_95 0 2519 (by decide +kernel)))

theorem holds18_80 : Block.ok 16 data18_80 :=
  Block.pass (b := (Block.add (Block.part data19_93 698 3306) (Block.part data19_94 0 1606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_93 698 3306 (by decide +kernel)) (Block.ok.part holds19_94 0 1606 (by decide +kernel)))

theorem holds18_79 : Block.ok 16 data18_79 :=
  Block.pass (b := (Block.add (Block.part data19_91 3801 203) (Block.add data19_92 (Block.part data19_93 0 698)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_91 3801 203 (by decide +kernel)) (Block.ok.add holds19_92 (Block.ok.part holds19_93 0 698 (by decide +kernel))))

theorem holds18_78 : Block.ok 16 data18_78 :=
  Block.pass (b := (Block.add (Block.part data19_90 2852 1151) (Block.part data19_91 0 3801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_90 2852 1151 (by decide +kernel)) (Block.ok.part holds19_91 0 3801 (by decide +kernel)))

theorem holds18_77 : Block.ok 16 data18_77 :=
  Block.pass (b := (Block.add (Block.part data19_89 2030 1974) (Block.part data19_90 0 2852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_89 2030 1974 (by decide +kernel)) (Block.ok.part holds19_90 0 2852 (by decide +kernel)))

theorem holds18_76 : Block.ok 16 data18_76 :=
  Block.pass (b := (Block.add (Block.part data19_88 1197 2807) (Block.part data19_89 0 2030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_88 1197 2807 (by decide +kernel)) (Block.ok.part holds19_89 0 2030 (by decide +kernel)))

theorem holds18_75 : Block.ok 16 data18_75 :=
  Block.pass (b := (Block.add (Block.part data19_87 185 3818) (Block.part data19_88 0 1197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_87 185 3818 (by decide +kernel)) (Block.ok.part holds19_88 0 1197 (by decide +kernel)))

theorem holds18_74 : Block.ok 16 data18_74 :=
  Block.pass (b := (Block.add (Block.part data19_85 3275 728) (Block.add data19_86 (Block.part data19_87 0 185)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_85 3275 728 (by decide +kernel)) (Block.ok.add holds19_86 (Block.ok.part holds19_87 0 185 (by decide +kernel))))
