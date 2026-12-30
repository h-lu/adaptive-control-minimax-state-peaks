module

public import PeakReview.Proofs.Edge20S016.Part00020

/-! Terminal root 20. The kernel checks every transition on 168,730 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_10 3186 788) (Block.part data19_11 0 3212))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3186 788 (by decide +kernel)) (Block.ok.part holds19_11 0 3212 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_9 3135 839) (Block.part data19_10 0 3186))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3135 839 (by decide +kernel)) (Block.ok.part holds19_10 0 3186 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_8 3402 572) (Block.part data19_9 0 3135))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3402 572 (by decide +kernel)) (Block.ok.part holds19_9 0 3135 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 3603 371) (Block.part data19_8 0 3402))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3603 371 (by decide +kernel)) (Block.ok.part holds19_8 0 3402 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 3676 298) (Block.part data19_7 0 3603))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3676 298 (by decide +kernel)) (Block.ok.part holds19_7 0 3603 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 3509 465) (Block.part data19_6 0 3676))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3509 465 (by decide +kernel)) (Block.ok.part holds19_6 0 3676 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 3542 432) (Block.part data19_5 0 3509))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3542 432 (by decide +kernel)) (Block.ok.part holds19_5 0 3509 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 3523 451) (Block.part data19_4 0 3542))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3523 451 (by decide +kernel)) (Block.ok.part holds19_4 0 3542 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3628 346) (Block.part data19_3 0 3523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3628 346 (by decide +kernel)) (Block.ok.part holds19_3 0 3523 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3735 239) (Block.part data19_2 0 3628))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3735 239 (by decide +kernel)) (Block.ok.part holds19_2 0 3628 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3780 194) (Block.part data19_1 0 3735))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3780 194 (by decide +kernel)) (Block.ok.part holds19_1 0 3735 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3780)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3780 (by decide +kernel))

theorem holds17_71 : Block.ok 20 data17_71 :=
  Block.pass (b := (Block.part data18_71 280 3733)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_71 280 3733 (by decide +kernel))

theorem holds17_70 : Block.ok 20 data17_70 :=
  Block.pass (b := (Block.add (Block.part data18_70 686 3326) (Block.part data18_71 0 280))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_70 686 3326 (by decide +kernel)) (Block.ok.part holds18_71 0 280 (by decide +kernel)))

theorem holds17_69 : Block.ok 20 data17_69 :=
  Block.pass (b := (Block.add (Block.part data18_69 1005 3007) (Block.part data18_70 0 686))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_69 1005 3007 (by decide +kernel)) (Block.ok.part holds18_70 0 686 (by decide +kernel)))

theorem holds17_68 : Block.ok 20 data17_68 :=
  Block.pass (b := (Block.add (Block.part data18_68 1345 2667) (Block.part data18_69 0 1005))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_68 1345 2667 (by decide +kernel)) (Block.ok.part holds18_69 0 1005 (by decide +kernel)))

theorem holds17_67 : Block.ok 20 data17_67 :=
  Block.pass (b := (Block.add (Block.part data18_67 1761 2251) (Block.part data18_68 0 1345))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_67 1761 2251 (by decide +kernel)) (Block.ok.part holds18_68 0 1345 (by decide +kernel)))

theorem holds17_66 : Block.ok 20 data17_66 :=
  Block.pass (b := (Block.add (Block.part data18_66 2180 1832) (Block.part data18_67 0 1761))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_66 2180 1832 (by decide +kernel)) (Block.ok.part holds18_67 0 1761 (by decide +kernel)))

theorem holds17_65 : Block.ok 20 data17_65 :=
  Block.pass (b := (Block.add (Block.part data18_65 2445 1568) (Block.part data18_66 0 2180))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_65 2445 1568 (by decide +kernel)) (Block.ok.part holds18_66 0 2180 (by decide +kernel)))

theorem holds17_64 : Block.ok 20 data17_64 :=
  Block.pass (b := (Block.add (Block.part data18_64 2689 1323) (Block.part data18_65 0 2445))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_64 2689 1323 (by decide +kernel)) (Block.ok.part holds18_65 0 2445 (by decide +kernel)))

theorem holds17_63 : Block.ok 20 data17_63 :=
  Block.pass (b := (Block.add (Block.part data18_63 2950 1062) (Block.part data18_64 0 2689))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_63 2950 1062 (by decide +kernel)) (Block.ok.part holds18_64 0 2689 (by decide +kernel)))

theorem holds17_62 : Block.ok 20 data17_62 :=
  Block.pass (b := (Block.add (Block.part data18_62 3242 770) (Block.part data18_63 0 2950))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_62 3242 770 (by decide +kernel)) (Block.ok.part holds18_63 0 2950 (by decide +kernel)))

theorem holds17_61 : Block.ok 20 data17_61 :=
  Block.pass (b := (Block.add (Block.part data18_61 3522 490) (Block.part data18_62 0 3242))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_61 3522 490 (by decide +kernel)) (Block.ok.part holds18_62 0 3242 (by decide +kernel)))

theorem holds17_60 : Block.ok 20 data17_60 :=
  Block.pass (b := (Block.add (Block.part data18_60 3721 291) (Block.part data18_61 0 3522))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_60 3721 291 (by decide +kernel)) (Block.ok.part holds18_61 0 3522 (by decide +kernel)))

theorem holds17_59 : Block.ok 20 data17_59 :=
  Block.pass (b := (Block.part data18_60 14 3707)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_60 14 3707 (by decide +kernel))

theorem holds17_58 : Block.ok 20 data17_58 :=
  Block.pass (b := (Block.add (Block.part data18_59 375 3638) (Block.part data18_60 0 14))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_59 375 3638 (by decide +kernel)) (Block.ok.part holds18_60 0 14 (by decide +kernel)))

theorem holds17_57 : Block.ok 20 data17_57 :=
  Block.pass (b := (Block.add (Block.part data18_58 623 3389) (Block.part data18_59 0 375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_58 623 3389 (by decide +kernel)) (Block.ok.part holds18_59 0 375 (by decide +kernel)))

theorem holds17_56 : Block.ok 20 data17_56 :=
  Block.pass (b := (Block.add (Block.part data18_57 675 3337) (Block.part data18_58 0 623))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 675 3337 (by decide +kernel)) (Block.ok.part holds18_58 0 623 (by decide +kernel)))

theorem holds17_55 : Block.ok 20 data17_55 :=
  Block.pass (b := (Block.add (Block.part data18_56 617 3395) (Block.part data18_57 0 675))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 617 3395 (by decide +kernel)) (Block.ok.part holds18_57 0 675 (by decide +kernel)))

theorem holds17_54 : Block.ok 20 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_55 538 3474) (Block.part data18_56 0 617))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_55 538 3474 (by decide +kernel)) (Block.ok.part holds18_56 0 617 (by decide +kernel)))

theorem holds17_53 : Block.ok 20 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_54 436 3576) (Block.part data18_55 0 538))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 436 3576 (by decide +kernel)) (Block.ok.part holds18_55 0 538 (by decide +kernel)))

theorem holds17_52 : Block.ok 20 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_53 366 3647) (Block.part data18_54 0 436))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 366 3647 (by decide +kernel)) (Block.ok.part holds18_54 0 436 (by decide +kernel)))

theorem holds17_51 : Block.ok 20 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_52 339 3673) (Block.part data18_53 0 366))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 339 3673 (by decide +kernel)) (Block.ok.part holds18_53 0 366 (by decide +kernel)))

theorem holds17_50 : Block.ok 20 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_51 416 3596) (Block.part data18_52 0 339))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_51 416 3596 (by decide +kernel)) (Block.ok.part holds18_52 0 339 (by decide +kernel)))

theorem holds17_49 : Block.ok 20 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_50 430 3582) (Block.part data18_51 0 416))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 430 3582 (by decide +kernel)) (Block.ok.part holds18_51 0 416 (by decide +kernel)))

theorem holds17_48 : Block.ok 20 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_49 460 3552) (Block.part data18_50 0 430))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 460 3552 (by decide +kernel)) (Block.ok.part holds18_50 0 430 (by decide +kernel)))

theorem holds17_47 : Block.ok 20 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_48 418 3594) (Block.part data18_49 0 460))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 418 3594 (by decide +kernel)) (Block.ok.part holds18_49 0 460 (by decide +kernel)))

theorem holds17_46 : Block.ok 20 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_47 398 3615) (Block.part data18_48 0 418))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 398 3615 (by decide +kernel)) (Block.ok.part holds18_48 0 418 (by decide +kernel)))

theorem holds17_45 : Block.ok 20 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_46 326 3686) (Block.part data18_47 0 398))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 326 3686 (by decide +kernel)) (Block.ok.part holds18_47 0 398 (by decide +kernel)))

theorem holds17_44 : Block.ok 20 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_45 298 3714) (Block.part data18_46 0 326))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 298 3714 (by decide +kernel)) (Block.ok.part holds18_46 0 326 (by decide +kernel)))

theorem holds17_43 : Block.ok 20 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_44 190 3822) (Block.part data18_45 0 298))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 190 3822 (by decide +kernel)) (Block.ok.part holds18_45 0 298 (by decide +kernel)))

theorem holds17_42 : Block.ok 20 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_43 171 3841) (Block.part data18_44 0 190))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 171 3841 (by decide +kernel)) (Block.ok.part holds18_44 0 190 (by decide +kernel)))
