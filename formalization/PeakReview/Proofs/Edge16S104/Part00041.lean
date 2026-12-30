module

public import PeakReview.Proofs.Edge16S104.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,844 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_59 2342 1674) (Block.part data19_60 0 3718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 2342 1674 (by decide +kernel)) (Block.ok.part holds19_60 0 3718 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_58 847 3170) (Block.part data19_59 0 2342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 847 3170 (by decide +kernel)) (Block.ok.part holds19_59 0 2342 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_56 3552 464) (Block.add data19_57 (Block.part data19_58 0 847)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 3552 464 (by decide +kernel)) (Block.ok.add holds19_57 (Block.ok.part holds19_58 0 847 (by decide +kernel))))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_55 2264 1753) (Block.part data19_56 0 3552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 2264 1753 (by decide +kernel)) (Block.ok.part holds19_56 0 3552 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_54 889 3128) (Block.part data19_55 0 2264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 889 3128 (by decide +kernel)) (Block.ok.part holds19_55 0 2264 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_52 3648 369) (Block.add data19_53 (Block.part data19_54 0 889)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 3648 369 (by decide +kernel)) (Block.ok.add holds19_53 (Block.ok.part holds19_54 0 889 (by decide +kernel))))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_51 2450 1567) (Block.part data19_52 0 3648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 2450 1567 (by decide +kernel)) (Block.ok.part holds19_52 0 3648 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_50 1246 2770) (Block.part data19_51 0 2450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 1246 2770 (by decide +kernel)) (Block.ok.part holds19_51 0 2450 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_49 61 3956) (Block.part data19_50 0 1246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 61 3956 (by decide +kernel)) (Block.ok.part holds19_50 0 1246 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_47 2773 1243) (Block.add data19_48 (Block.part data19_49 0 61)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 2773 1243 (by decide +kernel)) (Block.ok.add holds19_48 (Block.ok.part holds19_49 0 61 (by decide +kernel))))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_46 1686 2331) (Block.part data19_47 0 2773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 1686 2331 (by decide +kernel)) (Block.ok.part holds19_47 0 2773 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_45 550 3467) (Block.part data19_46 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 550 3467 (by decide +kernel)) (Block.ok.part holds19_46 0 1686 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_43 3382 635) (Block.add data19_44 (Block.part data19_45 0 550)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 3382 635 (by decide +kernel)) (Block.ok.add holds19_44 (Block.ok.part holds19_45 0 550 (by decide +kernel))))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_42 2093 1924) (Block.part data19_43 0 3382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 2093 1924 (by decide +kernel)) (Block.ok.part holds19_43 0 3382 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_41 1040 2977) (Block.part data19_42 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 1040 2977 (by decide +kernel)) (Block.ok.part holds19_42 0 2093 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_39 3938 79) (Block.add data19_40 (Block.part data19_41 0 1040)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 3938 79 (by decide +kernel)) (Block.ok.add holds19_40 (Block.ok.part holds19_41 0 1040 (by decide +kernel))))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_38 2870 1147) (Block.part data19_39 0 3938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 2870 1147 (by decide +kernel)) (Block.ok.part holds19_39 0 3938 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_37 1869 2147) (Block.part data19_38 0 2870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 1869 2147 (by decide +kernel)) (Block.ok.part holds19_38 0 2870 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_36 814 3203) (Block.part data19_37 0 1869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 814 3203 (by decide +kernel)) (Block.ok.part holds19_37 0 1869 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_34 3737 279) (Block.add data19_35 (Block.part data19_36 0 814)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 3737 279 (by decide +kernel)) (Block.ok.add holds19_35 (Block.ok.part holds19_36 0 814 (by decide +kernel))))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_33 2684 1333) (Block.part data19_34 0 3737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 2684 1333 (by decide +kernel)) (Block.ok.part holds19_34 0 3737 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_32 1745 2272) (Block.part data19_33 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 1745 2272 (by decide +kernel)) (Block.ok.part holds19_33 0 2684 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_31 683 3333) (Block.part data19_32 0 1745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 683 3333 (by decide +kernel)) (Block.ok.part holds19_32 0 1745 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_29 3711 306) (Block.add data19_30 (Block.part data19_31 0 683)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 3711 306 (by decide +kernel)) (Block.ok.add holds19_30 (Block.ok.part holds19_31 0 683 (by decide +kernel))))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_28 2641 1375) (Block.part data19_29 0 3711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 2641 1375 (by decide +kernel)) (Block.ok.part holds19_29 0 3711 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_27 1528 2489) (Block.part data19_28 0 2641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1528 2489 (by decide +kernel)) (Block.ok.part holds19_28 0 2641 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_26 486 3531) (Block.part data19_27 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 486 3531 (by decide +kernel)) (Block.ok.part holds19_27 0 1528 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_24 3467 550) (Block.add data19_25 (Block.part data19_26 0 486)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3467 550 (by decide +kernel)) (Block.ok.add holds19_25 (Block.ok.part holds19_26 0 486 (by decide +kernel))))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_23 2591 1426) (Block.part data19_24 0 3467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 2591 1426 (by decide +kernel)) (Block.ok.part holds19_24 0 3467 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_22 1574 2442) (Block.part data19_23 0 2591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1574 2442 (by decide +kernel)) (Block.ok.part holds19_23 0 2591 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_21 639 3378) (Block.part data19_22 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 639 3378 (by decide +kernel)) (Block.ok.part holds19_22 0 1574 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_19 3714 303) (Block.add data19_20 (Block.part data19_21 0 639)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 3714 303 (by decide +kernel)) (Block.ok.add holds19_20 (Block.ok.part holds19_21 0 639 (by decide +kernel))))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_18 2717 1299) (Block.part data19_19 0 3714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2717 1299 (by decide +kernel)) (Block.ok.part holds19_19 0 3714 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_17 1866 2151) (Block.part data19_18 0 2717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1866 2151 (by decide +kernel)) (Block.ok.part holds19_18 0 2717 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_16 1016 3001) (Block.part data19_17 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1016 3001 (by decide +kernel)) (Block.ok.part holds19_17 0 1866 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_14 4012 5) (Block.add data19_15 (Block.part data19_16 0 1016)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 4012 5 (by decide +kernel)) (Block.ok.add holds19_15 (Block.ok.part holds19_16 0 1016 (by decide +kernel))))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_13 2914 1103) (Block.part data19_14 0 4012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2914 1103 (by decide +kernel)) (Block.ok.part holds19_14 0 4012 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_12 2032 1984) (Block.part data19_13 0 2914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2032 1984 (by decide +kernel)) (Block.ok.part holds19_13 0 2914 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_11 955 3062) (Block.part data19_12 0 2032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 955 3062 (by decide +kernel)) (Block.ok.part holds19_12 0 2032 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 3872 144) (Block.add data19_10 (Block.part data19_11 0 955)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3872 144 (by decide +kernel)) (Block.ok.add holds19_10 (Block.ok.part holds19_11 0 955 (by decide +kernel))))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 2857 1160) (Block.part data19_9 0 3872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2857 1160 (by decide +kernel)) (Block.ok.part holds19_9 0 3872 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 1805 2212) (Block.part data19_8 0 2857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1805 2212 (by decide +kernel)) (Block.ok.part holds19_8 0 2857 (by decide +kernel)))
