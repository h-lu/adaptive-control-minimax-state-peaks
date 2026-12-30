module

public import PeakReview.Proofs.Edge16S020.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,471 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_24 2393 1614) (Block.part data22_25 0 1904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 2393 1614 (by decide +kernel)) (Block.ok.part holds22_25 0 1904 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_23 2837 1169) (Block.part data22_24 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 2837 1169 (by decide +kernel)) (Block.ok.part holds22_24 0 2393 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_22 3264 742) (Block.part data22_23 0 2837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 3264 742 (by decide +kernel)) (Block.ok.part holds22_23 0 2837 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_21 3551 455) (Block.part data22_22 0 3264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 3551 455 (by decide +kernel)) (Block.ok.part holds22_22 0 3264 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_20 3910 96) (Block.part data22_21 0 3551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3910 96 (by decide +kernel)) (Block.ok.part holds22_21 0 3551 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.part data22_20 253 3657)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_20 253 3657 (by decide +kernel))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_19 733 3274) (Block.part data22_20 0 253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 733 3274 (by decide +kernel)) (Block.ok.part holds22_20 0 253 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_18 1086 2920) (Block.part data22_19 0 733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 1086 2920 (by decide +kernel)) (Block.ok.part holds22_19 0 733 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_17 1324 2682) (Block.part data22_18 0 1086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 1324 2682 (by decide +kernel)) (Block.ok.part holds22_18 0 1086 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_16 1542 2464) (Block.part data22_17 0 1324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 1542 2464 (by decide +kernel)) (Block.ok.part holds22_17 0 1324 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_15 1732 2274) (Block.part data22_16 0 1542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1732 2274 (by decide +kernel)) (Block.ok.part holds22_16 0 1542 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 2007 2000) (Block.part data22_15 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 2007 2000 (by decide +kernel)) (Block.ok.part holds22_15 0 1732 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_13 2577 1429) (Block.part data22_14 0 2007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2577 1429 (by decide +kernel)) (Block.ok.part holds22_14 0 2007 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_12 3347 659) (Block.part data22_13 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 3347 659 (by decide +kernel)) (Block.ok.part holds22_13 0 2577 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.part data22_12 10 3337)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_12 10 3337 (by decide +kernel))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_11 498 3508) (Block.part data22_12 0 10))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 498 3508 (by decide +kernel)) (Block.ok.part holds22_12 0 10 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_10 793 3213) (Block.part data22_11 0 498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 793 3213 (by decide +kernel)) (Block.ok.part holds22_11 0 498 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_9 1075 2932) (Block.part data22_10 0 793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1075 2932 (by decide +kernel)) (Block.ok.part holds22_10 0 793 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_8 1292 2714) (Block.part data22_9 0 1075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1292 2714 (by decide +kernel)) (Block.ok.part holds22_9 0 1075 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 1558 2448) (Block.part data22_8 0 1292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1558 2448 (by decide +kernel)) (Block.ok.part holds22_8 0 1292 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 1890 2116) (Block.part data22_7 0 1558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1890 2116 (by decide +kernel)) (Block.ok.part holds22_7 0 1558 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 2287 1719) (Block.part data22_6 0 1890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2287 1719 (by decide +kernel)) (Block.ok.part holds22_6 0 1890 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 2740 1267) (Block.part data22_5 0 2287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2740 1267 (by decide +kernel)) (Block.ok.part holds22_5 0 2287 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 3224 782) (Block.part data22_4 0 2740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3224 782 (by decide +kernel)) (Block.ok.part holds22_4 0 2740 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 3529 477) (Block.part data22_3 0 3224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3529 477 (by decide +kernel)) (Block.ok.part holds22_3 0 3224 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3823 183) (Block.part data22_2 0 3529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3823 183 (by decide +kernel)) (Block.ok.part holds22_2 0 3529 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.part data22_1 27 3796)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 27 3796 (by decide +kernel))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.add data22_0 (Block.part data22_1 0 27))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds22_0 (Block.ok.part holds22_1 0 27 (by decide +kernel)))

theorem holds20_81 : Block.ok 16 data20_81 :=
  Block.pass (b := (Block.part data21_79 919 3071)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_79 919 3071 (by decide +kernel))

theorem holds20_80 : Block.ok 16 data20_80 :=
  Block.pass (b := (Block.add (Block.part data21_78 1561 2428) (Block.part data21_79 0 919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_78 1561 2428 (by decide +kernel)) (Block.ok.part holds21_79 0 919 (by decide +kernel)))

theorem holds20_79 : Block.ok 16 data20_79 :=
  Block.pass (b := (Block.add (Block.part data21_77 2103 1887) (Block.part data21_78 0 1561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_77 2103 1887 (by decide +kernel)) (Block.ok.part holds21_78 0 1561 (by decide +kernel)))

theorem holds20_78 : Block.ok 16 data20_78 :=
  Block.pass (b := (Block.add (Block.part data21_76 2505 1484) (Block.part data21_77 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_76 2505 1484 (by decide +kernel)) (Block.ok.part holds21_77 0 2103 (by decide +kernel)))

theorem holds20_77 : Block.ok 16 data20_77 :=
  Block.pass (b := (Block.add (Block.part data21_75 2906 1084) (Block.part data21_76 0 2505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_75 2906 1084 (by decide +kernel)) (Block.ok.part holds21_76 0 2505 (by decide +kernel)))

theorem holds20_76 : Block.ok 16 data20_76 :=
  Block.pass (b := (Block.add (Block.part data21_74 3305 684) (Block.part data21_75 0 2906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_74 3305 684 (by decide +kernel)) (Block.ok.part holds21_75 0 2906 (by decide +kernel)))

theorem holds20_75 : Block.ok 16 data20_75 :=
  Block.pass (b := (Block.add (Block.part data21_73 3535 454) (Block.part data21_74 0 3305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_73 3535 454 (by decide +kernel)) (Block.ok.part holds21_74 0 3305 (by decide +kernel)))

theorem holds20_74 : Block.ok 16 data20_74 :=
  Block.pass (b := (Block.add (Block.part data21_72 3653 337) (Block.part data21_73 0 3535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_72 3653 337 (by decide +kernel)) (Block.ok.part holds21_73 0 3535 (by decide +kernel)))

theorem holds20_73 : Block.ok 16 data20_73 :=
  Block.pass (b := (Block.add (Block.part data21_71 3692 297) (Block.part data21_72 0 3653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_71 3692 297 (by decide +kernel)) (Block.ok.part holds21_72 0 3653 (by decide +kernel)))

theorem holds20_72 : Block.ok 16 data20_72 :=
  Block.pass (b := (Block.add (Block.part data21_70 3711 279) (Block.part data21_71 0 3692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_70 3711 279 (by decide +kernel)) (Block.ok.part holds21_71 0 3692 (by decide +kernel)))

theorem holds20_71 : Block.ok 16 data20_71 :=
  Block.pass (b := (Block.add (Block.part data21_69 3813 176) (Block.part data21_70 0 3711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_69 3813 176 (by decide +kernel)) (Block.ok.part holds21_70 0 3711 (by decide +kernel)))

theorem holds20_70 : Block.ok 16 data20_70 :=
  Block.pass (b := (Block.add (Block.part data21_68 3975 14) (Block.part data21_69 0 3813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_68 3975 14 (by decide +kernel)) (Block.ok.part holds21_69 0 3813 (by decide +kernel)))

theorem holds20_69 : Block.ok 16 data20_69 :=
  Block.pass (b := (Block.part data21_68 23 3952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_68 23 3952 (by decide +kernel))

theorem holds20_68 : Block.ok 16 data20_68 :=
  Block.pass (b := (Block.add (Block.part data21_67 84 3906) (Block.part data21_68 0 23))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_67 84 3906 (by decide +kernel)) (Block.ok.part holds21_68 0 23 (by decide +kernel)))
