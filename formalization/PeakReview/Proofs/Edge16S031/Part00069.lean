module

public import PeakReview.Proofs.Edge16S031.Part00062

/-! Terminal root 16. The kernel checks every transition on 168,564 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 3462 531) (Block.add data19_9 (Block.part data19_10 0 321)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3462 531 (by decide +kernel)) (Block.ok.add holds19_9 (Block.ok.part holds19_10 0 321 (by decide +kernel))))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 2904 1088) (Block.part data19_8 0 3462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2904 1088 (by decide +kernel)) (Block.ok.part holds19_8 0 3462 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 2453 1540) (Block.part data19_7 0 2904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2453 1540 (by decide +kernel)) (Block.ok.part holds19_7 0 2904 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 1995 1998) (Block.part data19_6 0 2453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1995 1998 (by decide +kernel)) (Block.ok.part holds19_6 0 2453 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 1681 2311) (Block.part data19_5 0 1995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1681 2311 (by decide +kernel)) (Block.ok.part holds19_5 0 1995 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1259 2734) (Block.part data19_4 0 1681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1259 2734 (by decide +kernel)) (Block.ok.part holds19_4 0 1681 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 853 3139) (Block.part data19_3 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 853 3139 (by decide +kernel)) (Block.ok.part holds19_3 0 1259 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 407 3586) (Block.part data19_2 0 853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 407 3586 (by decide +kernel)) (Block.ok.part holds19_2 0 853 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 407 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_43 2582 1375) data18_44)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 2582 1375 (by decide +kernel)) holds18_44)

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_42 1174 2783) (Block.part data18_43 0 2582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 1174 2783 (by decide +kernel)) (Block.ok.part holds18_43 0 2582 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_40 3642 315) (Block.add data18_41 (Block.part data18_42 0 1174)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 3642 315 (by decide +kernel)) (Block.ok.add holds18_41 (Block.ok.part holds18_42 0 1174 (by decide +kernel))))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_39 2055 1902) (Block.part data18_40 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 2055 1902 (by decide +kernel)) (Block.ok.part holds18_40 0 3642 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_38 665 3292) (Block.part data18_39 0 2055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 665 3292 (by decide +kernel)) (Block.ok.part holds18_39 0 2055 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_36 3297 660) (Block.add data18_37 (Block.part data18_38 0 665)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 3297 660 (by decide +kernel)) (Block.ok.add holds18_37 (Block.ok.part holds18_38 0 665 (by decide +kernel))))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_35 1737 2220) (Block.part data18_36 0 3297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1737 2220 (by decide +kernel)) (Block.ok.part holds18_36 0 3297 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_34 252 3705) (Block.part data18_35 0 1737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 252 3705 (by decide +kernel)) (Block.ok.part holds18_35 0 1737 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_32 2885 1072) (Block.add data18_33 (Block.part data18_34 0 252)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 2885 1072 (by decide +kernel)) (Block.ok.add holds18_33 (Block.ok.part holds18_34 0 252 (by decide +kernel))))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_31 1515 2442) (Block.part data18_32 0 2885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 1515 2442 (by decide +kernel)) (Block.ok.part holds18_32 0 2885 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_30 129 3828) (Block.part data18_31 0 1515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 129 3828 (by decide +kernel)) (Block.ok.part holds18_31 0 1515 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_28 2717 1240) (Block.add data18_29 (Block.part data18_30 0 129)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 2717 1240 (by decide +kernel)) (Block.ok.add holds18_29 (Block.ok.part holds18_30 0 129 (by decide +kernel))))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_27 1463 2494) (Block.part data18_28 0 2717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 1463 2494 (by decide +kernel)) (Block.ok.part holds18_28 0 2717 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_26 266 3691) (Block.part data18_27 0 1463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 266 3691 (by decide +kernel)) (Block.ok.part holds18_27 0 1463 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_24 3063 894) (Block.add data18_25 (Block.part data18_26 0 266)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3063 894 (by decide +kernel)) (Block.ok.add holds18_25 (Block.ok.part holds18_26 0 266 (by decide +kernel))))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_23 1817 2140) (Block.part data18_24 0 3063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1817 2140 (by decide +kernel)) (Block.ok.part holds18_24 0 3063 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_22 463 3495) (Block.part data18_23 0 1817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 463 3495 (by decide +kernel)) (Block.ok.part holds18_23 0 1817 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 3211 746) (Block.add data18_21 (Block.part data18_22 0 463)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 3211 746 (by decide +kernel)) (Block.ok.add holds18_21 (Block.ok.part holds18_22 0 463 (by decide +kernel))))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_19 1954 2003) (Block.part data18_20 0 3211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1954 2003 (by decide +kernel)) (Block.ok.part holds18_20 0 3211 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_18 825 3132) (Block.part data18_19 0 1954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 825 3132 (by decide +kernel)) (Block.ok.part holds18_19 0 1954 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 3590 367) (Block.add data18_17 (Block.part data18_18 0 825)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3590 367 (by decide +kernel)) (Block.ok.add holds18_17 (Block.ok.part holds18_18 0 825 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 2283 1674) (Block.part data18_16 0 3590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2283 1674 (by decide +kernel)) (Block.ok.part holds18_16 0 3590 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_14 1113 2845) (Block.part data18_15 0 2283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 1113 2845 (by decide +kernel)) (Block.ok.part holds18_15 0 2283 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 3917 40) (Block.add data18_13 (Block.part data18_14 0 1113)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3917 40 (by decide +kernel)) (Block.ok.add holds18_13 (Block.ok.part holds18_14 0 1113 (by decide +kernel))))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 2791 1166) (Block.part data18_12 0 3917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2791 1166 (by decide +kernel)) (Block.ok.part holds18_12 0 3917 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 1543 2414) (Block.part data18_11 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1543 2414 (by decide +kernel)) (Block.ok.part holds18_11 0 2791 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_9 413 3544) (Block.part data18_10 0 1543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 413 3544 (by decide +kernel)) (Block.ok.part holds18_10 0 1543 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 3105 853) (Block.add data18_8 (Block.part data18_9 0 413)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3105 853 (by decide +kernel)) (Block.ok.add holds18_8 (Block.ok.part holds18_9 0 413 (by decide +kernel))))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 1770 2187) (Block.part data18_7 0 3105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1770 2187 (by decide +kernel)) (Block.ok.part holds18_7 0 3105 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 592 3365) (Block.part data18_6 0 1770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 592 3365 (by decide +kernel)) (Block.ok.part holds18_6 0 1770 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3475 482) (Block.add data18_4 (Block.part data18_5 0 592)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3475 482 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 592 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2450 1507) (Block.part data18_3 0 3475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2450 1507 (by decide +kernel)) (Block.ok.part holds18_3 0 3475 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1274 2683) (Block.part data18_2 0 2450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1274 2683 (by decide +kernel)) (Block.ok.part holds18_2 0 2450 (by decide +kernel)))
