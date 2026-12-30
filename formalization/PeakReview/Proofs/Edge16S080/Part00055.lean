module

public import PeakReview.Proofs.Edge16S080.Part00048

/-! Terminal root 16. The kernel checks every transition on 167,556 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_17 3573 438) (Block.part data20_18 0 3437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3573 438 (by decide +kernel)) (Block.ok.part holds20_18 0 3437 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_16 3598 414) (Block.part data20_17 0 3573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3598 414 (by decide +kernel)) (Block.ok.part holds20_17 0 3573 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_15 3720 292) (Block.part data20_16 0 3598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3720 292 (by decide +kernel)) (Block.ok.part holds20_16 0 3598 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_14 3863 149) (Block.part data20_15 0 3720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3863 149 (by decide +kernel)) (Block.ok.part holds20_15 0 3720 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 3963 49) (Block.part data20_14 0 3863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 3963 49 (by decide +kernel)) (Block.ok.part holds20_14 0 3863 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.part data20_13 15 3948)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_13 15 3948 (by decide +kernel))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_12 167 3845) (Block.part data20_13 0 15))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 167 3845 (by decide +kernel)) (Block.ok.part holds20_13 0 15 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_11 402 3609) (Block.part data20_12 0 167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 402 3609 (by decide +kernel)) (Block.ok.part holds20_12 0 167 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_10 588 3424) (Block.part data20_11 0 402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 588 3424 (by decide +kernel)) (Block.ok.part holds20_11 0 402 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_9 768 3244) (Block.part data20_10 0 588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 768 3244 (by decide +kernel)) (Block.ok.part holds20_10 0 588 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 971 3041) (Block.part data20_9 0 768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 971 3041 (by decide +kernel)) (Block.ok.part holds20_9 0 768 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 1287 2725) (Block.part data20_8 0 971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1287 2725 (by decide +kernel)) (Block.ok.part holds20_8 0 971 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 1441 2571) (Block.part data20_7 0 1287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1441 2571 (by decide +kernel)) (Block.ok.part holds20_7 0 1287 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1637 2374) (Block.part data20_6 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1637 2374 (by decide +kernel)) (Block.ok.part holds20_6 0 1441 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 1880 2132) (Block.part data20_5 0 1637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1880 2132 (by decide +kernel)) (Block.ok.part holds20_5 0 1637 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2303 1709) (Block.part data20_4 0 1880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2303 1709 (by decide +kernel)) (Block.ok.part holds20_4 0 1880 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2668 1344) (Block.part data20_3 0 2303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2668 1344 (by decide +kernel)) (Block.ok.part holds20_3 0 2303 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3068 944) (Block.part data20_2 0 2668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3068 944 (by decide +kernel)) (Block.ok.part holds20_2 0 2668 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3462 549) (Block.part data20_1 0 3068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3462 549 (by decide +kernel)) (Block.ok.part holds20_1 0 3068 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3462)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3462 (by decide +kernel))

theorem holds18_54 : Block.ok 16 data18_54 :=
  Block.pass (b := (Block.add (Block.part data19_62 3567 451) data19_63)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_62 3567 451 (by decide +kernel)) holds19_63)

theorem holds18_53 : Block.ok 16 data18_53 :=
  Block.pass (b := (Block.add (Block.part data19_61 3020 998) (Block.part data19_62 0 3567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_61 3020 998 (by decide +kernel)) (Block.ok.part holds19_62 0 3567 (by decide +kernel)))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_60 2372 1646) (Block.part data19_61 0 3020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 2372 1646 (by decide +kernel)) (Block.ok.part holds19_61 0 3020 (by decide +kernel)))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_59 1646 2372) (Block.part data19_60 0 2372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 1646 2372 (by decide +kernel)) (Block.ok.part holds19_60 0 2372 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_58 956 3062) (Block.part data19_59 0 1646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 956 3062 (by decide +kernel)) (Block.ok.part holds19_59 0 1646 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_57 225 3793) (Block.part data19_58 0 956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 225 3793 (by decide +kernel)) (Block.ok.part holds19_58 0 956 (by decide +kernel)))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_55 3548 470) (Block.add data19_56 (Block.part data19_57 0 225)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 3548 470 (by decide +kernel)) (Block.ok.add holds19_56 (Block.ok.part holds19_57 0 225 (by decide +kernel))))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_54 2854 1164) (Block.part data19_55 0 3548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 2854 1164 (by decide +kernel)) (Block.ok.part holds19_55 0 3548 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_53 2040 1978) (Block.part data19_54 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 2040 1978 (by decide +kernel)) (Block.ok.part holds19_54 0 2854 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_52 1324 2694) (Block.part data19_53 0 2040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 1324 2694 (by decide +kernel)) (Block.ok.part holds19_53 0 2040 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_51 603 3415) (Block.part data19_52 0 1324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 603 3415 (by decide +kernel)) (Block.ok.part holds19_52 0 1324 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_49 3732 286) (Block.add data19_50 (Block.part data19_51 0 603)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 3732 286 (by decide +kernel)) (Block.ok.add holds19_50 (Block.ok.part holds19_51 0 603 (by decide +kernel))))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_48 2931 1087) (Block.part data19_49 0 3732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 2931 1087 (by decide +kernel)) (Block.ok.part holds19_49 0 3732 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_47 2131 1887) (Block.part data19_48 0 2931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 2131 1887 (by decide +kernel)) (Block.ok.part holds19_48 0 2931 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_46 1283 2735) (Block.part data19_47 0 2131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 1283 2735 (by decide +kernel)) (Block.ok.part holds19_47 0 2131 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_45 589 3429) (Block.part data19_46 0 1283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 589 3429 (by decide +kernel)) (Block.ok.part holds19_46 0 1283 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_43 3981 37) (Block.add data19_44 (Block.part data19_45 0 589)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 3981 37 (by decide +kernel)) (Block.ok.add holds19_44 (Block.ok.part holds19_45 0 589 (by decide +kernel))))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_42 3228 790) (Block.part data19_43 0 3981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 3228 790 (by decide +kernel)) (Block.ok.part holds19_43 0 3981 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_41 2434 1584) (Block.part data19_42 0 3228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 2434 1584 (by decide +kernel)) (Block.ok.part holds19_42 0 3228 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_40 1551 2467) (Block.part data19_41 0 2434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 1551 2467 (by decide +kernel)) (Block.ok.part holds19_41 0 2434 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_39 734 3284) (Block.part data19_40 0 1551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 734 3284 (by decide +kernel)) (Block.ok.part holds19_40 0 1551 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_37 3995 23) (Block.add data19_38 (Block.part data19_39 0 734)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 3995 23 (by decide +kernel)) (Block.ok.add holds19_38 (Block.ok.part holds19_39 0 734 (by decide +kernel))))
