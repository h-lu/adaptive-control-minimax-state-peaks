module

public import PeakReview.Proofs.Edge16S110.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,456 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_24 497 3502) (Block.part data18_25 0 1611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 497 3502 (by decide +kernel)) (Block.ok.part holds18_25 0 1611 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 3230 769) (Block.add data18_23 (Block.part data18_24 0 497)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 3230 769 (by decide +kernel)) (Block.ok.add holds18_23 (Block.ok.part holds18_24 0 497 (by decide +kernel))))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 2152 1847) (Block.part data18_22 0 3230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2152 1847 (by decide +kernel)) (Block.ok.part holds18_22 0 3230 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 1008 2992) (Block.part data18_21 0 2152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1008 2992 (by decide +kernel)) (Block.ok.part holds18_21 0 2152 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 3952 47) (Block.add data18_19 (Block.part data18_20 0 1008)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3952 47 (by decide +kernel)) (Block.ok.add holds18_19 (Block.ok.part holds18_20 0 1008 (by decide +kernel))))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 2864 1136) (Block.part data18_18 0 3952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2864 1136 (by decide +kernel)) (Block.ok.part holds18_18 0 3952 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 1526 2473) (Block.part data18_17 0 2864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1526 2473 (by decide +kernel)) (Block.ok.part holds18_17 0 2864 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 341 3658) (Block.part data18_16 0 1526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 341 3658 (by decide +kernel)) (Block.ok.part holds18_16 0 1526 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 3291 708) (Block.add data18_14 (Block.part data18_15 0 341)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3291 708 (by decide +kernel)) (Block.ok.add holds18_14 (Block.ok.part holds18_15 0 341 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 2486 1513) (Block.part data18_13 0 3291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2486 1513 (by decide +kernel)) (Block.ok.part holds18_13 0 3291 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 1441 2559) (Block.part data18_12 0 2486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1441 2559 (by decide +kernel)) (Block.ok.part holds18_12 0 2486 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 555 3444) (Block.part data18_11 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 555 3444 (by decide +kernel)) (Block.ok.part holds18_11 0 1441 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 3497 503) (Block.add data18_9 (Block.part data18_10 0 555)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3497 503 (by decide +kernel)) (Block.ok.add holds18_9 (Block.ok.part holds18_10 0 555 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 2419 1580) (Block.part data18_8 0 3497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2419 1580 (by decide +kernel)) (Block.ok.part holds18_8 0 3497 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 1594 2405) (Block.part data18_7 0 2419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1594 2405 (by decide +kernel)) (Block.ok.part holds18_7 0 2419 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 613 3387) (Block.part data18_6 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 613 3387 (by decide +kernel)) (Block.ok.part holds18_6 0 1594 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3549 450) (Block.add data18_4 (Block.part data18_5 0 613)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3549 450 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 613 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2434 1566) (Block.part data18_3 0 3549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2434 1566 (by decide +kernel)) (Block.ok.part holds18_3 0 3549 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1357 2642) (Block.part data18_2 0 2434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1357 2642 (by decide +kernel)) (Block.ok.part holds18_2 0 2434 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1357 (by decide +kernel)))

theorem holds16_57 : Block.ok 16 data16_57 :=
  Block.pass (b := (Block.add (Block.part data17_83 2000 2015) data17_84)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_83 2000 2015 (by decide +kernel)) holds17_84)

theorem holds16_56 : Block.ok 16 data16_56 :=
  Block.pass (b := (Block.add (Block.part data17_81 3998 17) (Block.add data17_82 (Block.part data17_83 0 2000)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_81 3998 17 (by decide +kernel)) (Block.ok.add holds17_82 (Block.ok.part holds17_83 0 2000 (by decide +kernel))))

theorem holds16_55 : Block.ok 16 data16_55 :=
  Block.pass (b := (Block.add (Block.part data17_80 2012 2003) (Block.part data17_81 0 3998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_80 2012 2003 (by decide +kernel)) (Block.ok.part holds17_81 0 3998 (by decide +kernel)))

theorem holds16_54 : Block.ok 16 data16_54 :=
  Block.pass (b := (Block.add (Block.part data17_78 3834 181) (Block.add data17_79 (Block.part data17_80 0 2012)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_78 3834 181 (by decide +kernel)) (Block.ok.add holds17_79 (Block.ok.part holds17_80 0 2012 (by decide +kernel))))

theorem holds16_53 : Block.ok 16 data16_53 :=
  Block.pass (b := (Block.add (Block.part data17_77 1858 2157) (Block.part data17_78 0 3834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_77 1858 2157 (by decide +kernel)) (Block.ok.part holds17_78 0 3834 (by decide +kernel)))

theorem holds16_52 : Block.ok 16 data16_52 :=
  Block.pass (b := (Block.add (Block.part data17_75 3672 342) (Block.add data17_76 (Block.part data17_77 0 1858)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_75 3672 342 (by decide +kernel)) (Block.ok.add holds17_76 (Block.ok.part holds17_77 0 1858 (by decide +kernel))))

theorem holds16_51 : Block.ok 16 data16_51 :=
  Block.pass (b := (Block.add (Block.part data17_74 1465 2550) (Block.part data17_75 0 3672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_74 1465 2550 (by decide +kernel)) (Block.ok.part holds17_75 0 3672 (by decide +kernel)))

theorem holds16_50 : Block.ok 16 data16_50 :=
  Block.pass (b := (Block.add (Block.part data17_72 3228 787) (Block.add data17_73 (Block.part data17_74 0 1465)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_72 3228 787 (by decide +kernel)) (Block.ok.add holds17_73 (Block.ok.part holds17_74 0 1465 (by decide +kernel))))

theorem holds16_49 : Block.ok 16 data16_49 :=
  Block.pass (b := (Block.add (Block.part data17_71 1215 2800) (Block.part data17_72 0 3228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_71 1215 2800 (by decide +kernel)) (Block.ok.part holds17_72 0 3228 (by decide +kernel)))

theorem holds16_48 : Block.ok 16 data16_48 :=
  Block.pass (b := (Block.add (Block.part data17_69 3148 867) (Block.add data17_70 (Block.part data17_71 0 1215)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_69 3148 867 (by decide +kernel)) (Block.ok.add holds17_70 (Block.ok.part holds17_71 0 1215 (by decide +kernel))))

theorem holds16_47 : Block.ok 16 data16_47 :=
  Block.pass (b := (Block.add (Block.part data17_68 1091 2924) (Block.part data17_69 0 3148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_68 1091 2924 (by decide +kernel)) (Block.ok.part holds17_69 0 3148 (by decide +kernel)))

theorem holds16_46 : Block.ok 16 data16_46 :=
  Block.pass (b := (Block.add (Block.part data17_66 3045 969) (Block.add data17_67 (Block.part data17_68 0 1091)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_66 3045 969 (by decide +kernel)) (Block.ok.add holds17_67 (Block.ok.part holds17_68 0 1091 (by decide +kernel))))

theorem holds16_45 : Block.ok 16 data16_45 :=
  Block.pass (b := (Block.add (Block.part data17_65 910 3105) (Block.part data17_66 0 3045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_65 910 3105 (by decide +kernel)) (Block.ok.part holds17_66 0 3045 (by decide +kernel)))

theorem holds16_44 : Block.ok 16 data16_44 :=
  Block.pass (b := (Block.add (Block.part data17_63 2872 1143) (Block.add data17_64 (Block.part data17_65 0 910)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_63 2872 1143 (by decide +kernel)) (Block.ok.add holds17_64 (Block.ok.part holds17_65 0 910 (by decide +kernel))))

theorem holds16_43 : Block.ok 16 data16_43 :=
  Block.pass (b := (Block.add (Block.part data17_62 689 3326) (Block.part data17_63 0 2872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_62 689 3326 (by decide +kernel)) (Block.ok.part holds17_63 0 2872 (by decide +kernel)))

theorem holds16_42 : Block.ok 16 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_60 2603 1412) (Block.add data17_61 (Block.part data17_62 0 689)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_60 2603 1412 (by decide +kernel)) (Block.ok.add holds17_61 (Block.ok.part holds17_62 0 689 (by decide +kernel))))

theorem holds16_41 : Block.ok 16 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_59 436 3579) (Block.part data17_60 0 2603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_59 436 3579 (by decide +kernel)) (Block.ok.part holds17_60 0 2603 (by decide +kernel)))

theorem holds16_40 : Block.ok 16 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_57 2250 1765) (Block.add data17_58 (Block.part data17_59 0 436)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_57 2250 1765 (by decide +kernel)) (Block.ok.add holds17_58 (Block.ok.part holds17_59 0 436 (by decide +kernel))))

theorem holds16_39 : Block.ok 16 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_56 303 3711) (Block.part data17_57 0 2250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_56 303 3711 (by decide +kernel)) (Block.ok.part holds17_57 0 2250 (by decide +kernel)))

theorem holds16_38 : Block.ok 16 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_54 2287 1728) (Block.add data17_55 (Block.part data17_56 0 303)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_54 2287 1728 (by decide +kernel)) (Block.ok.add holds17_55 (Block.ok.part holds17_56 0 303 (by decide +kernel))))

theorem holds16_37 : Block.ok 16 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_53 235 3780) (Block.part data17_54 0 2287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 235 3780 (by decide +kernel)) (Block.ok.part holds17_54 0 2287 (by decide +kernel)))

theorem holds16_36 : Block.ok 16 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_51 2202 1813) (Block.add data17_52 (Block.part data17_53 0 235)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_51 2202 1813 (by decide +kernel)) (Block.ok.add holds17_52 (Block.ok.part holds17_53 0 235 (by decide +kernel))))
