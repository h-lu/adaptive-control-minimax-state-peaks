module

public import PeakReview.Proofs.Edge16S026.Part00062

/-! Terminal root 16. The kernel checks every transition on 166,894 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_54 3864 115) (Block.add data19_55 (Block.part data19_56 0 1142)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 3864 115 (by decide +kernel)) (Block.ok.add holds19_55 (Block.ok.part holds19_56 0 1142 (by decide +kernel))))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_53 2665 1314) (Block.part data19_54 0 3864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 2665 1314 (by decide +kernel)) (Block.ok.part holds19_54 0 3864 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_52 1315 2664) (Block.part data19_53 0 2665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 1315 2664 (by decide +kernel)) (Block.ok.part holds19_53 0 2665 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_51 72 3907) (Block.part data19_52 0 1315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 72 3907 (by decide +kernel)) (Block.ok.part holds19_52 0 1315 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_49 2825 1153) (Block.add data19_50 (Block.part data19_51 0 72)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 2825 1153 (by decide +kernel)) (Block.ok.add holds19_50 (Block.ok.part holds19_51 0 72 (by decide +kernel))))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_48 1574 2405) (Block.part data19_49 0 2825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 1574 2405 (by decide +kernel)) (Block.ok.part holds19_49 0 2825 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_47 433 3546) (Block.part data19_48 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 433 3546 (by decide +kernel)) (Block.ok.part holds19_48 0 1574 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_45 3300 679) (Block.add data19_46 (Block.part data19_47 0 433)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 3300 679 (by decide +kernel)) (Block.ok.add holds19_46 (Block.ok.part holds19_47 0 433 (by decide +kernel))))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_44 2302 1677) (Block.part data19_45 0 3300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 2302 1677 (by decide +kernel)) (Block.ok.part holds19_45 0 3300 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_43 1175 2804) (Block.part data19_44 0 2302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 1175 2804 (by decide +kernel)) (Block.ok.part holds19_44 0 2302 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_41 3969 10) (Block.add data19_42 (Block.part data19_43 0 1175)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 3969 10 (by decide +kernel)) (Block.ok.add holds19_42 (Block.ok.part holds19_43 0 1175 (by decide +kernel))))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_40 2796 1183) (Block.part data19_41 0 3969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 2796 1183 (by decide +kernel)) (Block.ok.part holds19_41 0 3969 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_39 1490 2489) (Block.part data19_40 0 2796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 1490 2489 (by decide +kernel)) (Block.ok.part holds19_40 0 2796 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_38 408 3571) (Block.part data19_39 0 1490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 408 3571 (by decide +kernel)) (Block.ok.part holds19_39 0 1490 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_36 3341 638) (Block.add data19_37 (Block.part data19_38 0 408)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 3341 638 (by decide +kernel)) (Block.ok.add holds19_37 (Block.ok.part holds19_38 0 408 (by decide +kernel))))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_35 2163 1815) (Block.part data19_36 0 3341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 2163 1815 (by decide +kernel)) (Block.ok.part holds19_36 0 3341 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_34 959 3020) (Block.part data19_35 0 2163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 959 3020 (by decide +kernel)) (Block.ok.part holds19_35 0 2163 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_33 116 3863) (Block.part data19_34 0 959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 116 3863 (by decide +kernel)) (Block.ok.part holds19_34 0 959 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_31 3125 854) (Block.add data19_32 (Block.part data19_33 0 116)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3125 854 (by decide +kernel)) (Block.ok.add holds19_32 (Block.ok.part holds19_33 0 116 (by decide +kernel))))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_30 2267 1712) (Block.part data19_31 0 3125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2267 1712 (by decide +kernel)) (Block.ok.part holds19_31 0 3125 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_29 1421 2558) (Block.part data19_30 0 2267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 1421 2558 (by decide +kernel)) (Block.ok.part holds19_30 0 2267 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_28 582 3396) (Block.part data19_29 0 1421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 582 3396 (by decide +kernel)) (Block.ok.part holds19_29 0 1421 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_26 3673 306) (Block.add data19_27 (Block.part data19_28 0 582)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 3673 306 (by decide +kernel)) (Block.ok.add holds19_27 (Block.ok.part holds19_28 0 582 (by decide +kernel))))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_25 2883 1096) (Block.part data19_26 0 3673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 2883 1096 (by decide +kernel)) (Block.ok.part holds19_26 0 3673 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_24 2056 1923) (Block.part data19_25 0 2883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2056 1923 (by decide +kernel)) (Block.ok.part holds19_25 0 2883 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_23 1330 2649) (Block.part data19_24 0 2056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1330 2649 (by decide +kernel)) (Block.ok.part holds19_24 0 2056 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_22 614 3365) (Block.part data19_23 0 1330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 614 3365 (by decide +kernel)) (Block.ok.part holds19_23 0 1330 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_20 3976 3) (Block.add data19_21 (Block.part data19_22 0 614)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3976 3 (by decide +kernel)) (Block.ok.add holds19_21 (Block.ok.part holds19_22 0 614 (by decide +kernel))))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_19 3332 647) (Block.part data19_20 0 3976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 3332 647 (by decide +kernel)) (Block.ok.part holds19_20 0 3976 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_18 2570 1409) (Block.part data19_19 0 3332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2570 1409 (by decide +kernel)) (Block.ok.part holds19_19 0 3332 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_17 1950 2029) (Block.part data19_18 0 2570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1950 2029 (by decide +kernel)) (Block.ok.part holds19_18 0 2570 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_16 1318 2661) (Block.part data19_17 0 1950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1318 2661 (by decide +kernel)) (Block.ok.part holds19_17 0 1950 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_15 743 3236) (Block.part data19_16 0 1318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 743 3236 (by decide +kernel)) (Block.ok.part holds19_16 0 1318 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_14 107 3871) (Block.part data19_15 0 743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 107 3871 (by decide +kernel)) (Block.ok.part holds19_15 0 743 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 3400 579) (Block.add data19_13 (Block.part data19_14 0 107)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 3400 579 (by decide +kernel)) (Block.ok.add holds19_13 (Block.ok.part holds19_14 0 107 (by decide +kernel))))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 2893 1086) (Block.part data19_12 0 3400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2893 1086 (by decide +kernel)) (Block.ok.part holds19_12 0 3400 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 2247 1732) (Block.part data19_11 0 2893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 2247 1732 (by decide +kernel)) (Block.ok.part holds19_11 0 2893 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 1486 2493) (Block.part data19_10 0 2247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1486 2493 (by decide +kernel)) (Block.ok.part holds19_10 0 2247 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 659 3320) (Block.part data19_9 0 1486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 659 3320 (by decide +kernel)) (Block.ok.part holds19_9 0 1486 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 3820 159) (Block.add data19_7 (Block.part data19_8 0 659)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3820 159 (by decide +kernel)) (Block.ok.add holds19_7 (Block.ok.part holds19_8 0 659 (by decide +kernel))))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 3193 786) (Block.part data19_6 0 3820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3193 786 (by decide +kernel)) (Block.ok.part holds19_6 0 3820 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 2532 1447) (Block.part data19_5 0 3193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2532 1447 (by decide +kernel)) (Block.ok.part holds19_5 0 3193 (by decide +kernel)))
