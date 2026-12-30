module

public import PeakReview.Proofs.Edge20S015.Part00026

/-! Terminal root 20. The kernel checks every transition on 168,549 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 940 3091) (Block.part data19_7 0 410))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 940 3091 (by decide +kernel)) (Block.ok.part holds19_7 0 410 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 1686 2344) (Block.part data19_6 0 940))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1686 2344 (by decide +kernel)) (Block.ok.part holds19_6 0 940 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 2591 1440) (Block.part data19_5 0 1686))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2591 1440 (by decide +kernel)) (Block.ok.part holds19_5 0 1686 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 3460 570) (Block.part data19_4 0 2591))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3460 570 (by decide +kernel)) (Block.ok.part holds19_4 0 2591 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.part data19_3 254 3206)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_3 254 3206 (by decide +kernel))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 1211 2820) (Block.part data19_3 0 254))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1211 2820 (by decide +kernel)) (Block.ok.part holds19_3 0 254 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 2130 1900) (Block.part data19_2 0 1211))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2130 1900 (by decide +kernel)) (Block.ok.part holds19_2 0 1211 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3081 949) (Block.part data19_1 0 2130))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3081 949 (by decide +kernel)) (Block.ok.part holds19_1 0 2130 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3081)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3081 (by decide +kernel))

theorem holds17_55 : Block.ok 20 data17_55 :=
  Block.pass (b := (Block.part data18_51 1267 2696)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_51 1267 2696 (by decide +kernel))

theorem holds17_54 : Block.ok 20 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_50 2517 1445) (Block.part data18_51 0 1267))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 2517 1445 (by decide +kernel)) (Block.ok.part holds18_51 0 1267 (by decide +kernel)))

theorem holds17_53 : Block.ok 20 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_49 3628 334) (Block.part data18_50 0 2517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 3628 334 (by decide +kernel)) (Block.ok.part holds18_50 0 2517 (by decide +kernel)))

theorem holds17_52 : Block.ok 20 data17_52 :=
  Block.pass (b := (Block.part data18_49 698 2930)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_49 698 2930 (by decide +kernel))

theorem holds17_51 : Block.ok 20 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_48 1590 2372) (Block.part data18_49 0 698))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 1590 2372 (by decide +kernel)) (Block.ok.part holds18_49 0 698 (by decide +kernel)))

theorem holds17_50 : Block.ok 20 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_47 2505 1457) (Block.part data18_48 0 1590))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 2505 1457 (by decide +kernel)) (Block.ok.part holds18_48 0 1590 (by decide +kernel)))

theorem holds17_49 : Block.ok 20 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_46 3269 694) (Block.part data18_47 0 2505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 3269 694 (by decide +kernel)) (Block.ok.part holds18_47 0 2505 (by decide +kernel)))

theorem holds17_48 : Block.ok 20 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_45 3657 305) (Block.part data18_46 0 3269))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 3657 305 (by decide +kernel)) (Block.ok.part holds18_46 0 3269 (by decide +kernel)))

theorem holds17_47 : Block.ok 20 data17_47 :=
  Block.pass (b := (Block.part data18_45 40 3617)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_45 40 3617 (by decide +kernel))

theorem holds17_46 : Block.ok 20 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_44 265 3697) (Block.part data18_45 0 40))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 265 3697 (by decide +kernel)) (Block.ok.part holds18_45 0 40 (by decide +kernel)))

theorem holds17_45 : Block.ok 20 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_43 591 3371) (Block.part data18_44 0 265))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 591 3371 (by decide +kernel)) (Block.ok.part holds18_44 0 265 (by decide +kernel)))

theorem holds17_44 : Block.ok 20 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_42 658 3304) (Block.part data18_43 0 591))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 658 3304 (by decide +kernel)) (Block.ok.part holds18_43 0 591 (by decide +kernel)))

theorem holds17_43 : Block.ok 20 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_41 765 3197) (Block.part data18_42 0 658))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 765 3197 (by decide +kernel)) (Block.ok.part holds18_42 0 658 (by decide +kernel)))

theorem holds17_42 : Block.ok 20 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_40 810 3153) (Block.part data18_41 0 765))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 810 3153 (by decide +kernel)) (Block.ok.part holds18_41 0 765 (by decide +kernel)))

theorem holds17_41 : Block.ok 20 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_39 759 3203) (Block.part data18_40 0 810))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 759 3203 (by decide +kernel)) (Block.ok.part holds18_40 0 810 (by decide +kernel)))

theorem holds17_40 : Block.ok 20 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_38 802 3160) (Block.part data18_39 0 759))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 802 3160 (by decide +kernel)) (Block.ok.part holds18_39 0 759 (by decide +kernel)))

theorem holds17_39 : Block.ok 20 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_37 875 3087) (Block.part data18_38 0 802))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 875 3087 (by decide +kernel)) (Block.ok.part holds18_38 0 802 (by decide +kernel)))

theorem holds17_38 : Block.ok 20 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_36 1055 2907) (Block.part data18_37 0 875))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 1055 2907 (by decide +kernel)) (Block.ok.part holds18_37 0 875 (by decide +kernel)))

theorem holds17_37 : Block.ok 20 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_35 1055 2907) (Block.part data18_36 0 1055))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1055 2907 (by decide +kernel)) (Block.ok.part holds18_36 0 1055 (by decide +kernel)))

theorem holds17_36 : Block.ok 20 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_34 1028 2935) (Block.part data18_35 0 1055))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1028 2935 (by decide +kernel)) (Block.ok.part holds18_35 0 1055 (by decide +kernel)))

theorem holds17_35 : Block.ok 20 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_33 1076 2886) (Block.part data18_34 0 1028))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 1076 2886 (by decide +kernel)) (Block.ok.part holds18_34 0 1028 (by decide +kernel)))

theorem holds17_34 : Block.ok 20 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_32 1235 2727) (Block.part data18_33 0 1076))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 1235 2727 (by decide +kernel)) (Block.ok.part holds18_33 0 1076 (by decide +kernel)))

theorem holds17_33 : Block.ok 20 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_31 1312 2650) (Block.part data18_32 0 1235))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 1312 2650 (by decide +kernel)) (Block.ok.part holds18_32 0 1235 (by decide +kernel)))

theorem holds17_32 : Block.ok 20 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_30 1312 2650) (Block.part data18_31 0 1312))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 1312 2650 (by decide +kernel)) (Block.ok.part holds18_31 0 1312 (by decide +kernel)))

theorem holds17_31 : Block.ok 20 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_29 1474 2488) (Block.part data18_30 0 1312))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1474 2488 (by decide +kernel)) (Block.ok.part holds18_30 0 1312 (by decide +kernel)))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_28 1626 2337) (Block.part data18_29 0 1474))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 1626 2337 (by decide +kernel)) (Block.ok.part holds18_29 0 1474 (by decide +kernel)))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_27 1834 2128) (Block.part data18_28 0 1626))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 1834 2128 (by decide +kernel)) (Block.ok.part holds18_28 0 1626 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_26 1835 2127) (Block.part data18_27 0 1834))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 1835 2127 (by decide +kernel)) (Block.ok.part holds18_27 0 1834 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_25 1838 2124) (Block.part data18_26 0 1835))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1838 2124 (by decide +kernel)) (Block.ok.part holds18_26 0 1835 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_24 1994 1968) (Block.part data18_25 0 1838))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 1994 1968 (by decide +kernel)) (Block.ok.part holds18_25 0 1838 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_23 2082 1881) (Block.part data18_24 0 1994))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2082 1881 (by decide +kernel)) (Block.ok.part holds18_24 0 1994 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_22 2288 1674) (Block.part data18_23 0 2082))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2288 1674 (by decide +kernel)) (Block.ok.part holds18_23 0 2082 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_21 2517 1445) (Block.part data18_22 0 2288))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2517 1445 (by decide +kernel)) (Block.ok.part holds18_22 0 2288 (by decide +kernel)))
