module

public import PeakReview.Proofs.Edge16S078.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,249 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_5 1646 2132) (Block.part Edge16S078S001.data0_6 0 1742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_5 1646 2132 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_6 0 1742 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_4 1646 2131) (Block.part Edge16S078S001.data0_5 0 1646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_4 1646 2131 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_5 0 1646 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_3 1683 2095) (Block.part Edge16S078S001.data0_4 0 1646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_3 1683 2095 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_4 0 1646 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_2 1665 2112) (Block.part Edge16S078S001.data0_3 0 1683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_2 1665 2112 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_3 0 1683 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_1 1697 2081) (Block.part Edge16S078S001.data0_2 0 1665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_1 1697 2081 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_2 0 1665 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_0 1622 2155) (Block.part Edge16S078S001.data0_1 0 1697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_0 1622 2155 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_1 0 1697 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S000.data0_12 1472 2306) (Block.part Edge16S078S001.data0_0 0 1622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S000.holds0_12 1472 2306 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_0 0 1622 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S000.data0_11 1293 2485) (Block.part Edge16S078S000.data0_12 0 1472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S000.holds0_11 1293 2485 (by decide +kernel)) (Block.ok.part Edge16S078S000.holds0_12 0 1472 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S000.data0_10 1063 2714) (Block.part Edge16S078S000.data0_11 0 1293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S000.holds0_10 1063 2714 (by decide +kernel)) (Block.ok.part Edge16S078S000.holds0_11 0 1293 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S000.data0_9 688 3090) (Block.part Edge16S078S000.data0_10 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S000.holds0_9 688 3090 (by decide +kernel)) (Block.ok.part Edge16S078S000.holds0_10 0 1063 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S000.data0_8 402 3375) (Block.part Edge16S078S000.data0_9 0 688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S000.holds0_8 402 3375 (by decide +kernel)) (Block.ok.part Edge16S078S000.holds0_9 0 688 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S000.data0_7 323 3455) (Block.part Edge16S078S000.data0_8 0 402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S000.holds0_7 323 3455 (by decide +kernel)) (Block.ok.part Edge16S078S000.holds0_8 0 402 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S000.data0_6 346 3431) (Block.part Edge16S078S000.data0_7 0 323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S000.holds0_6 346 3431 (by decide +kernel)) (Block.ok.part Edge16S078S000.holds0_7 0 323 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S000.data0_5 419 3359) (Block.part Edge16S078S000.data0_6 0 346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S000.holds0_5 419 3359 (by decide +kernel)) (Block.ok.part Edge16S078S000.holds0_6 0 346 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S000.data0_4 395 3382) (Block.part Edge16S078S000.data0_5 0 419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S000.holds0_4 395 3382 (by decide +kernel)) (Block.ok.part Edge16S078S000.holds0_5 0 419 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S000.data0_3 414 3364) (Block.part Edge16S078S000.data0_4 0 395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S000.holds0_3 414 3364 (by decide +kernel)) (Block.ok.part Edge16S078S000.holds0_4 0 395 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S000.data0_2 300 3477) (Block.part Edge16S078S000.data0_3 0 414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S000.holds0_2 300 3477 (by decide +kernel)) (Block.ok.part Edge16S078S000.holds0_3 0 414 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S000.data0_1 209 3569) (Block.part Edge16S078S000.data0_2 0 300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S000.holds0_1 209 3569 (by decide +kernel)) (Block.ok.part Edge16S078S000.holds0_2 0 300 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.add Edge16S078S000.data0_0 (Block.part Edge16S078S000.data0_1 0 209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add Edge16S078S000.holds0_0 (Block.ok.part Edge16S078S000.holds0_1 0 209 (by decide +kernel)))

theorem holds19_99 : Block.ok 16 data19_99 :=
  Block.pass (b := (Block.part data20_102 159 3864)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_102 159 3864 (by decide +kernel))

theorem holds19_98 : Block.ok 16 data19_98 :=
  Block.pass (b := (Block.add (Block.part data20_101 200 3823) (Block.part data20_102 0 159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_101 200 3823 (by decide +kernel)) (Block.ok.part holds20_102 0 159 (by decide +kernel)))

theorem holds19_97 : Block.ok 16 data19_97 :=
  Block.pass (b := (Block.add (Block.part data20_100 89 3934) (Block.part data20_101 0 200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_100 89 3934 (by decide +kernel)) (Block.ok.part holds20_101 0 200 (by decide +kernel)))

theorem holds19_96 : Block.ok 16 data19_96 :=
  Block.pass (b := (Block.add (Block.part data20_99 3 4019) (Block.part data20_100 0 89))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_99 3 4019 (by decide +kernel)) (Block.ok.part holds20_100 0 89 (by decide +kernel)))

theorem holds19_95 : Block.ok 16 data19_95 :=
  Block.pass (b := (Block.add (Block.part data20_97 3798 225) (Block.add data20_98 (Block.part data20_99 0 3)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_97 3798 225 (by decide +kernel)) (Block.ok.add holds20_98 (Block.ok.part holds20_99 0 3 (by decide +kernel))))

theorem holds19_94 : Block.ok 16 data19_94 :=
  Block.pass (b := (Block.add (Block.part data20_96 3739 283) (Block.part data20_97 0 3798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_96 3739 283 (by decide +kernel)) (Block.ok.part holds20_97 0 3798 (by decide +kernel)))

theorem holds19_93 : Block.ok 16 data19_93 :=
  Block.pass (b := (Block.add (Block.part data20_95 3683 340) (Block.part data20_96 0 3739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_95 3683 340 (by decide +kernel)) (Block.ok.part holds20_96 0 3739 (by decide +kernel)))

theorem holds19_92 : Block.ok 16 data19_92 :=
  Block.pass (b := (Block.add (Block.part data20_94 3467 556) (Block.part data20_95 0 3683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_94 3467 556 (by decide +kernel)) (Block.ok.part holds20_95 0 3683 (by decide +kernel)))

theorem holds19_91 : Block.ok 16 data19_91 :=
  Block.pass (b := (Block.add (Block.part data20_93 3238 784) (Block.part data20_94 0 3467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_93 3238 784 (by decide +kernel)) (Block.ok.part holds20_94 0 3467 (by decide +kernel)))

theorem holds19_90 : Block.ok 16 data19_90 :=
  Block.pass (b := (Block.add (Block.part data20_92 2930 1093) (Block.part data20_93 0 3238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_92 2930 1093 (by decide +kernel)) (Block.ok.part holds20_93 0 3238 (by decide +kernel)))

theorem holds19_89 : Block.ok 16 data19_89 :=
  Block.pass (b := (Block.add (Block.part data20_91 2729 1294) (Block.part data20_92 0 2930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_91 2729 1294 (by decide +kernel)) (Block.ok.part holds20_92 0 2930 (by decide +kernel)))

theorem holds19_88 : Block.ok 16 data19_88 :=
  Block.pass (b := (Block.add (Block.part data20_90 2289 1733) (Block.part data20_91 0 2729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_90 2289 1733 (by decide +kernel)) (Block.ok.part holds20_91 0 2729 (by decide +kernel)))

theorem holds19_87 : Block.ok 16 data19_87 :=
  Block.pass (b := (Block.add (Block.part data20_89 1693 2330) (Block.part data20_90 0 2289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_89 1693 2330 (by decide +kernel)) (Block.ok.part holds20_90 0 2289 (by decide +kernel)))

theorem holds19_86 : Block.ok 16 data19_86 :=
  Block.pass (b := (Block.add (Block.part data20_88 1410 2613) (Block.part data20_89 0 1693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_88 1410 2613 (by decide +kernel)) (Block.ok.part holds20_89 0 1693 (by decide +kernel)))

theorem holds19_85 : Block.ok 16 data19_85 :=
  Block.pass (b := (Block.add (Block.part data20_87 1225 2797) (Block.part data20_88 0 1410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_87 1225 2797 (by decide +kernel)) (Block.ok.part holds20_88 0 1410 (by decide +kernel)))

theorem holds19_84 : Block.ok 16 data19_84 :=
  Block.pass (b := (Block.add (Block.part data20_86 950 3073) (Block.part data20_87 0 1225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_86 950 3073 (by decide +kernel)) (Block.ok.part holds20_87 0 1225 (by decide +kernel)))

theorem holds19_83 : Block.ok 16 data19_83 :=
  Block.pass (b := (Block.add (Block.part data20_85 610 3413) (Block.part data20_86 0 950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_85 610 3413 (by decide +kernel)) (Block.ok.part holds20_86 0 950 (by decide +kernel)))

theorem holds19_82 : Block.ok 16 data19_82 :=
  Block.pass (b := (Block.add (Block.part data20_84 185 3837) (Block.part data20_85 0 610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_84 185 3837 (by decide +kernel)) (Block.ok.part holds20_85 0 610 (by decide +kernel)))

theorem holds19_81 : Block.ok 16 data19_81 :=
  Block.pass (b := (Block.add (Block.part data20_82 3972 51) (Block.add data20_83 (Block.part data20_84 0 185)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_82 3972 51 (by decide +kernel)) (Block.ok.add holds20_83 (Block.ok.part holds20_84 0 185 (by decide +kernel))))

theorem holds19_80 : Block.ok 16 data19_80 :=
  Block.pass (b := (Block.add (Block.part data20_81 3852 170) (Block.part data20_82 0 3972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_81 3852 170 (by decide +kernel)) (Block.ok.part holds20_82 0 3972 (by decide +kernel)))

theorem holds19_79 : Block.ok 16 data19_79 :=
  Block.pass (b := (Block.add (Block.part data20_80 3834 189) (Block.part data20_81 0 3852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_80 3834 189 (by decide +kernel)) (Block.ok.part holds20_81 0 3852 (by decide +kernel)))

theorem holds19_78 : Block.ok 16 data19_78 :=
  Block.pass (b := (Block.add (Block.part data20_79 3797 226) (Block.part data20_80 0 3834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_79 3797 226 (by decide +kernel)) (Block.ok.part holds20_80 0 3834 (by decide +kernel)))

theorem holds19_77 : Block.ok 16 data19_77 :=
  Block.pass (b := (Block.add (Block.part data20_78 3716 306) (Block.part data20_79 0 3797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_78 3716 306 (by decide +kernel)) (Block.ok.part holds20_79 0 3797 (by decide +kernel)))
