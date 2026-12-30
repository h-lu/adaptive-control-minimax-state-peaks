module

public import PeakReview.Proofs.Edge16S025.Part00013

/-! Terminal root 16. The kernel checks every transition on 162,363 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S025
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 1921 1898) (Block.part data21_4 0 1412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1921 1898 (by decide +kernel)) (Block.ok.part holds21_4 0 1412 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2491 1328) (Block.part data21_3 0 1921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2491 1328 (by decide +kernel)) (Block.ok.part holds21_3 0 1921 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2997 822) (Block.part data21_2 0 2491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2997 822 (by decide +kernel)) (Block.ok.part holds21_2 0 2491 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3413 405) (Block.part data21_1 0 2997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3413 405 (by decide +kernel)) (Block.ok.part holds21_1 0 2997 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3413)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3413 (by decide +kernel))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.part data20_18 8 3892)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_18 8 3892 (by decide +kernel))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_16 3893 7) (Block.add data20_17 (Block.part data20_18 0 8)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3893 7 (by decide +kernel)) (Block.ok.add holds20_17 (Block.ok.part holds20_18 0 8 (by decide +kernel))))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.part data20_16 69 3824)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_16 69 3824 (by decide +kernel))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_15 52 3847) (Block.part data20_16 0 69))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 52 3847 (by decide +kernel)) (Block.ok.part holds20_16 0 69 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_14 64 3836) (Block.part data20_15 0 52))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 64 3836 (by decide +kernel)) (Block.ok.part holds20_15 0 52 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_13 222 3678) (Block.part data20_14 0 64))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 222 3678 (by decide +kernel)) (Block.ok.part holds20_14 0 64 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 183 3717) (Block.part data20_13 0 222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 183 3717 (by decide +kernel)) (Block.ok.part holds20_13 0 222 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 446 3453) (Block.part data20_12 0 183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 446 3453 (by decide +kernel)) (Block.ok.part holds20_12 0 183 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 569 3331) (Block.part data20_11 0 446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 569 3331 (by decide +kernel)) (Block.ok.part holds20_11 0 446 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 580 3320) (Block.part data20_10 0 569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 580 3320 (by decide +kernel)) (Block.ok.part holds20_10 0 569 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 646 3254) (Block.part data20_9 0 580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 646 3254 (by decide +kernel)) (Block.ok.part holds20_9 0 580 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 649 3250) (Block.part data20_8 0 646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 649 3250 (by decide +kernel)) (Block.ok.part holds20_8 0 646 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 386 3514) (Block.part data20_7 0 649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 386 3514 (by decide +kernel)) (Block.ok.part holds20_7 0 649 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 235 3665) (Block.part data20_6 0 386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 235 3665 (by decide +kernel)) (Block.ok.part holds20_6 0 386 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 186 3714) (Block.part data20_5 0 235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 186 3714 (by decide +kernel)) (Block.ok.part holds20_5 0 235 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 136 3763) (Block.part data20_4 0 186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 136 3763 (by decide +kernel)) (Block.ok.part holds20_4 0 186 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 71 3829) (Block.part data20_3 0 136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 71 3829 (by decide +kernel)) (Block.ok.part holds20_3 0 136 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3843 56) (Block.add data20_1 (Block.part data20_2 0 71)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3843 56 (by decide +kernel)) (Block.ok.add holds20_1 (Block.ok.part holds20_2 0 71 (by decide +kernel))))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3843)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3843 (by decide +kernel))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_17 3407 486) data19_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 3407 486 (by decide +kernel)) holds19_18)

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_16 2829 1064) (Block.part data19_17 0 3407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2829 1064 (by decide +kernel)) (Block.ok.part holds19_17 0 3407 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_15 2317 1576) (Block.part data19_16 0 2829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2317 1576 (by decide +kernel)) (Block.ok.part holds19_16 0 2829 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_14 1676 2217) (Block.part data19_15 0 2317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 1676 2217 (by decide +kernel)) (Block.ok.part holds19_15 0 2317 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 1223 2670) (Block.part data19_14 0 1676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1223 2670 (by decide +kernel)) (Block.ok.part holds19_14 0 1676 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 895 2998) (Block.part data19_13 0 1223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 895 2998 (by decide +kernel)) (Block.ok.part holds19_13 0 1223 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 492 3401) (Block.part data19_12 0 895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 492 3401 (by decide +kernel)) (Block.ok.part holds19_12 0 895 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 17 3876) (Block.part data19_11 0 492))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 17 3876 (by decide +kernel)) (Block.ok.part holds19_11 0 492 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 3541 352) (Block.add data19_9 (Block.part data19_10 0 17)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3541 352 (by decide +kernel)) (Block.ok.add holds19_9 (Block.ok.part holds19_10 0 17 (by decide +kernel))))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 3076 817) (Block.part data19_8 0 3541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3076 817 (by decide +kernel)) (Block.ok.part holds19_8 0 3541 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 2538 1355) (Block.part data19_7 0 3076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2538 1355 (by decide +kernel)) (Block.ok.part holds19_7 0 3076 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 1977 1916) (Block.part data19_6 0 2538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1977 1916 (by decide +kernel)) (Block.ok.part holds19_6 0 2538 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 1532 2361) (Block.part data19_5 0 1977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1532 2361 (by decide +kernel)) (Block.ok.part holds19_5 0 1977 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1025 2868) (Block.part data19_4 0 1532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1025 2868 (by decide +kernel)) (Block.ok.part holds19_4 0 1532 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 588 3305) (Block.part data19_3 0 1025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 588 3305 (by decide +kernel)) (Block.ok.part holds19_3 0 1025 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 208 3685) (Block.part data19_2 0 588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 208 3685 (by decide +kernel)) (Block.ok.part holds19_2 0 588 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 208 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_15 2781 1038) data18_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2781 1038 (by decide +kernel)) holds18_16)
