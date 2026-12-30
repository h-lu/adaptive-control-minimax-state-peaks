module

public import PeakReview.Proofs.Edge16S086.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,462 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_34 400 3615) (Block.part data20_35 0 552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 400 3615 (by decide +kernel)) (Block.ok.part holds20_35 0 552 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_33 192 3822) (Block.part data20_34 0 400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 192 3822 (by decide +kernel)) (Block.ok.part holds20_34 0 400 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_32 45 3969) (Block.part data20_33 0 192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 45 3969 (by decide +kernel)) (Block.ok.part holds20_33 0 192 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_30 3838 176) (Block.add data20_31 (Block.part data20_32 0 45)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 3838 176 (by decide +kernel)) (Block.ok.add holds20_31 (Block.ok.part holds20_32 0 45 (by decide +kernel))))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_29 3702 313) (Block.part data20_30 0 3838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 3702 313 (by decide +kernel)) (Block.ok.part holds20_30 0 3838 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_28 3396 618) (Block.part data20_29 0 3702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 3396 618 (by decide +kernel)) (Block.ok.part holds20_29 0 3702 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_27 3056 958) (Block.part data20_28 0 3396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 3056 958 (by decide +kernel)) (Block.ok.part holds20_28 0 3396 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_26 2678 1337) (Block.part data20_27 0 3056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 2678 1337 (by decide +kernel)) (Block.ok.part holds20_27 0 3056 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_25 2371 1643) (Block.part data20_26 0 2678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 2371 1643 (by decide +kernel)) (Block.ok.part holds20_26 0 2678 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_24 1932 2082) (Block.part data20_25 0 2371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 1932 2082 (by decide +kernel)) (Block.ok.part holds20_25 0 2371 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_23 1669 2346) (Block.part data20_24 0 1932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 1669 2346 (by decide +kernel)) (Block.ok.part holds20_24 0 1932 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_22 1389 2625) (Block.part data20_23 0 1669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 1389 2625 (by decide +kernel)) (Block.ok.part holds20_23 0 1669 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_21 1230 2785) (Block.part data20_22 0 1389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 1230 2785 (by decide +kernel)) (Block.ok.part holds20_22 0 1389 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_20 993 3021) (Block.part data20_21 0 1230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 993 3021 (by decide +kernel)) (Block.ok.part holds20_21 0 1230 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_19 884 3130) (Block.part data20_20 0 993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 884 3130 (by decide +kernel)) (Block.ok.part holds20_20 0 993 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_18 726 3289) (Block.part data20_19 0 884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 726 3289 (by decide +kernel)) (Block.ok.part holds20_19 0 884 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_17 631 3383) (Block.part data20_18 0 726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 631 3383 (by decide +kernel)) (Block.ok.part holds20_18 0 726 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_16 455 3559) (Block.part data20_17 0 631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 455 3559 (by decide +kernel)) (Block.ok.part holds20_17 0 631 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_15 219 3796) (Block.part data20_16 0 455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 219 3796 (by decide +kernel)) (Block.ok.part holds20_16 0 455 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_14 160 3854) (Block.part data20_15 0 219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 160 3854 (by decide +kernel)) (Block.ok.part holds20_15 0 219 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_13 139 3876) (Block.part data20_14 0 160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 139 3876 (by decide +kernel)) (Block.ok.part holds20_14 0 160 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 96 3918) (Block.part data20_13 0 139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 96 3918 (by decide +kernel)) (Block.ok.part holds20_13 0 139 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add data20_11 (Block.part data20_12 0 96))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_11 (Block.ok.part holds20_12 0 96 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.part data20_10 10 4005)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_10 10 4005 (by decide +kernel))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 42 3972) (Block.part data20_10 0 10))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 42 3972 (by decide +kernel)) (Block.ok.part holds20_10 0 10 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 105 3909) (Block.part data20_9 0 42))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 105 3909 (by decide +kernel)) (Block.ok.part holds20_9 0 42 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 59 3956) (Block.part data20_8 0 105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 59 3956 (by decide +kernel)) (Block.ok.part holds20_8 0 105 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 3945 70) (Block.add data20_6 (Block.part data20_7 0 59)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3945 70 (by decide +kernel)) (Block.ok.add holds20_6 (Block.ok.part holds20_7 0 59 (by decide +kernel))))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 3849 165) (Block.part data20_5 0 3945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3849 165 (by decide +kernel)) (Block.ok.part holds20_5 0 3945 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 3830 184) (Block.part data20_4 0 3849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3830 184 (by decide +kernel)) (Block.ok.part holds20_4 0 3849 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 3878 137) (Block.part data20_3 0 3830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3878 137 (by decide +kernel)) (Block.ok.part holds20_3 0 3830 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 4006 8) (Block.part data20_2 0 3878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 4006 8 (by decide +kernel)) (Block.ok.part holds20_2 0 3878 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.part data20_1 75 3931)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 75 3931 (by decide +kernel))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 75))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 75 (by decide +kernel)))

theorem holds18_70 : Block.ok 16 data18_70 :=
  Block.pass (b := (Block.add (Block.part data19_81 3430 584) data19_82)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_81 3430 584 (by decide +kernel)) holds19_82)

theorem holds18_69 : Block.ok 16 data18_69 :=
  Block.pass (b := (Block.add (Block.part data19_80 2783 1231) (Block.part data19_81 0 3430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_80 2783 1231 (by decide +kernel)) (Block.ok.part holds19_81 0 3430 (by decide +kernel)))

theorem holds18_68 : Block.ok 16 data18_68 :=
  Block.pass (b := (Block.add (Block.part data19_79 2140 1874) (Block.part data19_80 0 2783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_79 2140 1874 (by decide +kernel)) (Block.ok.part holds19_80 0 2783 (by decide +kernel)))

theorem holds18_67 : Block.ok 16 data18_67 :=
  Block.pass (b := (Block.add (Block.part data19_78 1488 2527) (Block.part data19_79 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_78 1488 2527 (by decide +kernel)) (Block.ok.part holds19_79 0 2140 (by decide +kernel)))

theorem holds18_66 : Block.ok 16 data18_66 :=
  Block.pass (b := (Block.add (Block.part data19_77 789 3225) (Block.part data19_78 0 1488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_77 789 3225 (by decide +kernel)) (Block.ok.part holds19_78 0 1488 (by decide +kernel)))

theorem holds18_65 : Block.ok 16 data18_65 :=
  Block.pass (b := (Block.add (Block.part data19_76 164 3850) (Block.part data19_77 0 789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_76 164 3850 (by decide +kernel)) (Block.ok.part holds19_77 0 789 (by decide +kernel)))

theorem holds18_64 : Block.ok 16 data18_64 :=
  Block.pass (b := (Block.add (Block.part data19_74 3506 508) (Block.add data19_75 (Block.part data19_76 0 164)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_74 3506 508 (by decide +kernel)) (Block.ok.add holds19_75 (Block.ok.part holds19_76 0 164 (by decide +kernel))))

theorem holds18_63 : Block.ok 16 data18_63 :=
  Block.pass (b := (Block.add (Block.part data19_73 2902 1113) (Block.part data19_74 0 3506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_73 2902 1113 (by decide +kernel)) (Block.ok.part holds19_74 0 3506 (by decide +kernel)))
