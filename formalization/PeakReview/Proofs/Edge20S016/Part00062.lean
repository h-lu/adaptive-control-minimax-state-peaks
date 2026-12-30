module

public import PeakReview.Proofs.Edge20S016.Part00055

/-! Terminal root 20. The kernel checks every transition on 167,290 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_34 : Block.ok 20 data14_34 :=
  Block.pass (b := (Block.add (Block.part data15_44 4 3993) (Block.part data15_45 0 1018))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_44 4 3993 (by decide +kernel)) (Block.ok.part holds15_45 0 1018 (by decide +kernel)))

theorem holds14_33 : Block.ok 20 data14_33 :=
  Block.pass (b := (Block.add (Block.part data15_42 3060 938) (Block.add data15_43 (Block.part data15_44 0 4)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_42 3060 938 (by decide +kernel)) (Block.ok.add holds15_43 (Block.ok.part holds15_44 0 4 (by decide +kernel))))

theorem holds14_32 : Block.ok 20 data14_32 :=
  Block.pass (b := (Block.add (Block.part data15_41 1988 2009) (Block.part data15_42 0 3060))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_41 1988 2009 (by decide +kernel)) (Block.ok.part holds15_42 0 3060 (by decide +kernel)))

theorem holds14_31 : Block.ok 20 data14_31 :=
  Block.pass (b := (Block.add (Block.part data15_40 955 3042) (Block.part data15_41 0 1988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_40 955 3042 (by decide +kernel)) (Block.ok.part holds15_41 0 1988 (by decide +kernel)))

theorem holds14_30 : Block.ok 20 data14_30 :=
  Block.pass (b := (Block.add (Block.part data15_38 3761 236) (Block.add data15_39 (Block.part data15_40 0 955)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_38 3761 236 (by decide +kernel)) (Block.ok.add holds15_39 (Block.ok.part holds15_40 0 955 (by decide +kernel))))

theorem holds14_29 : Block.ok 20 data14_29 :=
  Block.pass (b := (Block.add (Block.part data15_37 2490 1507) (Block.part data15_38 0 3761))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_37 2490 1507 (by decide +kernel)) (Block.ok.part holds15_38 0 3761 (by decide +kernel)))

theorem holds14_28 : Block.ok 20 data14_28 :=
  Block.pass (b := (Block.add (Block.part data15_36 1356 2642) (Block.part data15_37 0 2490))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_36 1356 2642 (by decide +kernel)) (Block.ok.part holds15_37 0 2490 (by decide +kernel)))

theorem holds14_27 : Block.ok 20 data14_27 :=
  Block.pass (b := (Block.add (Block.part data15_35 174 3823) (Block.part data15_36 0 1356))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_35 174 3823 (by decide +kernel)) (Block.ok.part holds15_36 0 1356 (by decide +kernel)))

theorem holds14_26 : Block.ok 20 data14_26 :=
  Block.pass (b := (Block.add (Block.part data15_33 3246 751) (Block.add data15_34 (Block.part data15_35 0 174)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_33 3246 751 (by decide +kernel)) (Block.ok.add holds15_34 (Block.ok.part holds15_35 0 174 (by decide +kernel))))

theorem holds14_25 : Block.ok 20 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_32 2445 1552) (Block.part data15_33 0 3246))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_32 2445 1552 (by decide +kernel)) (Block.ok.part holds15_33 0 3246 (by decide +kernel)))

theorem holds14_24 : Block.ok 20 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_31 1630 2368) (Block.part data15_32 0 2445))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_31 1630 2368 (by decide +kernel)) (Block.ok.part holds15_32 0 2445 (by decide +kernel)))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_30 606 3391) (Block.part data15_31 0 1630))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 606 3391 (by decide +kernel)) (Block.ok.part holds15_31 0 1630 (by decide +kernel)))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_28 3459 539) (Block.add data15_29 (Block.part data15_30 0 606)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 3459 539 (by decide +kernel)) (Block.ok.add holds15_29 (Block.ok.part holds15_30 0 606 (by decide +kernel))))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_27 2289 1708) (Block.part data15_28 0 3459))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 2289 1708 (by decide +kernel)) (Block.ok.part holds15_28 0 3459 (by decide +kernel)))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_26 1079 2918) (Block.part data15_27 0 2289))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 1079 2918 (by decide +kernel)) (Block.ok.part holds15_27 0 2289 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_24 3705 292) (Block.add data15_25 (Block.part data15_26 0 1079)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 3705 292 (by decide +kernel)) (Block.ok.add holds15_25 (Block.ok.part holds15_26 0 1079 (by decide +kernel))))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_23 2352 1645) (Block.part data15_24 0 3705))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 2352 1645 (by decide +kernel)) (Block.ok.part holds15_24 0 3705 (by decide +kernel)))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_22 973 3025) (Block.part data15_23 0 2352))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 973 3025 (by decide +kernel)) (Block.ok.part holds15_23 0 2352 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_20 3556 441) (Block.add data15_21 (Block.part data15_22 0 973)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 3556 441 (by decide +kernel)) (Block.ok.add holds15_21 (Block.ok.part holds15_22 0 973 (by decide +kernel))))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_19 2198 1800) (Block.part data15_20 0 3556))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2198 1800 (by decide +kernel)) (Block.ok.part holds15_20 0 3556 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_18 799 3198) (Block.part data15_19 0 2198))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 799 3198 (by decide +kernel)) (Block.ok.part holds15_19 0 2198 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_16 3353 644) (Block.add data15_17 (Block.part data15_18 0 799)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 3353 644 (by decide +kernel)) (Block.ok.add holds15_17 (Block.ok.part holds15_18 0 799 (by decide +kernel))))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_15 1967 2030) (Block.part data15_16 0 3353))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 1967 2030 (by decide +kernel)) (Block.ok.part holds15_16 0 3353 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 644 3354) (Block.part data15_15 0 1967))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 644 3354 (by decide +kernel)) (Block.ok.part holds15_15 0 1967 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 3491 506) (Block.add data15_13 (Block.part data15_14 0 644)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 3491 506 (by decide +kernel)) (Block.ok.add holds15_13 (Block.ok.part holds15_14 0 644 (by decide +kernel))))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 2219 1779) (Block.part data15_12 0 3491))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 2219 1779 (by decide +kernel)) (Block.ok.part holds15_12 0 3491 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 831 3166) (Block.part data15_11 0 2219))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 831 3166 (by decide +kernel)) (Block.ok.part holds15_11 0 2219 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 3557 441) (Block.add data15_9 (Block.part data15_10 0 831)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3557 441 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 831 (by decide +kernel))))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 2380 1617) (Block.part data15_8 0 3557))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 2380 1617 (by decide +kernel)) (Block.ok.part holds15_8 0 3557 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 1174 2823) (Block.part data15_7 0 2380))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 1174 2823 (by decide +kernel)) (Block.ok.part holds15_7 0 2380 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 3936 61) (Block.add data15_5 (Block.part data15_6 0 1174)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 3936 61 (by decide +kernel)) (Block.ok.add holds15_5 (Block.ok.part holds15_6 0 1174 (by decide +kernel))))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 2997 1000) (Block.part data15_4 0 3936))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 2997 1000 (by decide +kernel)) (Block.ok.part holds15_4 0 3936 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2009 1989) (Block.part data15_3 0 2997))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2009 1989 (by decide +kernel)) (Block.ok.part holds15_3 0 2997 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 957 3040) (Block.part data15_2 0 2009))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 957 3040 (by decide +kernel)) (Block.ok.part holds15_2 0 2009 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 957))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 957 (by decide +kernel)))

theorem holds13_31 : Block.ok 20 data13_31 :=
  Block.pass (b := (Block.add (Block.part data14_40 3205 786) data14_41)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_40 3205 786 (by decide +kernel)) holds14_41)

theorem holds13_30 : Block.ok 20 data13_30 :=
  Block.pass (b := (Block.add (Block.part data14_39 2034 1957) (Block.part data14_40 0 3205))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_39 2034 1957 (by decide +kernel)) (Block.ok.part holds14_40 0 3205 (by decide +kernel)))

theorem holds13_29 : Block.ok 20 data13_29 :=
  Block.pass (b := (Block.add (Block.part data14_38 951 3040) (Block.part data14_39 0 2034))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_38 951 3040 (by decide +kernel)) (Block.ok.part holds14_39 0 2034 (by decide +kernel)))

theorem holds13_28 : Block.ok 20 data13_28 :=
  Block.pass (b := (Block.add (Block.part data14_36 3820 171) (Block.add data14_37 (Block.part data14_38 0 951)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_36 3820 171 (by decide +kernel)) (Block.ok.add holds14_37 (Block.ok.part holds14_38 0 951 (by decide +kernel))))

theorem holds13_27 : Block.ok 20 data13_27 :=
  Block.pass (b := (Block.add (Block.part data14_35 2898 1093) (Block.part data14_36 0 3820))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_35 2898 1093 (by decide +kernel)) (Block.ok.part holds14_36 0 3820 (by decide +kernel)))

theorem holds13_26 : Block.ok 20 data13_26 :=
  Block.pass (b := (Block.add (Block.part data14_34 1838 2153) (Block.part data14_35 0 2898))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_34 1838 2153 (by decide +kernel)) (Block.ok.part holds14_35 0 2898 (by decide +kernel)))

theorem holds13_25 : Block.ok 20 data13_25 :=
  Block.pass (b := (Block.add (Block.part data14_33 746 3245) (Block.part data14_34 0 1838))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_33 746 3245 (by decide +kernel)) (Block.ok.part holds14_34 0 1838 (by decide +kernel)))
