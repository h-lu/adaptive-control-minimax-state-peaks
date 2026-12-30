module

public import PeakReview.Proofs.Edge16S092.Part00062

/-! Terminal root 16. The kernel checks every transition on 166,792 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_37 3504 504) (Block.add data19_38 (Block.part data19_39 0 484)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 3504 504 (by decide +kernel)) (Block.ok.add holds19_38 (Block.ok.part holds19_39 0 484 (by decide +kernel))))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_36 2867 1142) (Block.part data19_37 0 3504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 2867 1142 (by decide +kernel)) (Block.ok.part holds19_37 0 3504 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_35 2101 1907) (Block.part data19_36 0 2867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 2101 1907 (by decide +kernel)) (Block.ok.part holds19_36 0 2867 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_34 1166 2843) (Block.part data19_35 0 2101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 1166 2843 (by decide +kernel)) (Block.ok.part holds19_35 0 2101 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_33 205 3804) (Block.part data19_34 0 1166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 205 3804 (by decide +kernel)) (Block.ok.part holds19_34 0 1166 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_31 3381 628) (Block.add data19_32 (Block.part data19_33 0 205)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3381 628 (by decide +kernel)) (Block.ok.add holds19_32 (Block.ok.part holds19_33 0 205 (by decide +kernel))))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_30 2565 1443) (Block.part data19_31 0 3381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2565 1443 (by decide +kernel)) (Block.ok.part holds19_31 0 3381 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_29 1665 2344) (Block.part data19_30 0 2565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 1665 2344 (by decide +kernel)) (Block.ok.part holds19_30 0 2565 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_28 854 3154) (Block.part data19_29 0 1665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 854 3154 (by decide +kernel)) (Block.ok.part holds19_29 0 1665 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_27 104 3905) (Block.part data19_28 0 854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 104 3905 (by decide +kernel)) (Block.ok.part holds19_28 0 854 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_25 3449 559) (Block.add data19_26 (Block.part data19_27 0 104)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3449 559 (by decide +kernel)) (Block.ok.add holds19_26 (Block.ok.part holds19_27 0 104 (by decide +kernel))))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_24 2746 1263) (Block.part data19_25 0 3449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2746 1263 (by decide +kernel)) (Block.ok.part holds19_25 0 3449 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_23 2068 1940) (Block.part data19_24 0 2746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 2068 1940 (by decide +kernel)) (Block.ok.part holds19_24 0 2746 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_22 1257 2752) (Block.part data19_23 0 2068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1257 2752 (by decide +kernel)) (Block.ok.part holds19_23 0 2068 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 224 3784) (Block.part data19_22 0 1257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 224 3784 (by decide +kernel)) (Block.ok.part holds19_22 0 1257 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_19 3494 515) (Block.add data19_20 (Block.part data19_21 0 224)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 3494 515 (by decide +kernel)) (Block.ok.add holds19_20 (Block.ok.part holds19_21 0 224 (by decide +kernel))))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_18 2716 1292) (Block.part data19_19 0 3494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2716 1292 (by decide +kernel)) (Block.ok.part holds19_19 0 3494 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_17 1954 2055) (Block.part data19_18 0 2716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1954 2055 (by decide +kernel)) (Block.ok.part holds19_18 0 2716 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_16 1173 2835) (Block.part data19_17 0 1954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1173 2835 (by decide +kernel)) (Block.ok.part holds19_17 0 1954 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_15 327 3682) (Block.part data19_16 0 1173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 327 3682 (by decide +kernel)) (Block.ok.part holds19_16 0 1173 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 3509 500) (Block.add data19_14 (Block.part data19_15 0 327)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3509 500 (by decide +kernel)) (Block.ok.add holds19_14 (Block.ok.part holds19_15 0 327 (by decide +kernel))))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 2876 1133) (Block.part data19_13 0 3509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2876 1133 (by decide +kernel)) (Block.ok.part holds19_13 0 3509 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 2358 1650) (Block.part data19_12 0 2876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2358 1650 (by decide +kernel)) (Block.ok.part holds19_12 0 2876 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 1927 2082) (Block.part data19_11 0 2358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1927 2082 (by decide +kernel)) (Block.ok.part holds19_11 0 2358 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 1533 2475) (Block.part data19_10 0 1927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1533 2475 (by decide +kernel)) (Block.ok.part holds19_10 0 1927 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 1010 2999) (Block.part data19_9 0 1533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1010 2999 (by decide +kernel)) (Block.ok.part holds19_9 0 1533 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 550 3458) (Block.part data19_8 0 1010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 550 3458 (by decide +kernel)) (Block.ok.part holds19_8 0 1010 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 327 3682) (Block.part data19_7 0 550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 327 3682 (by decide +kernel)) (Block.ok.part holds19_7 0 550 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 180 3829) (Block.part data19_6 0 327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 180 3829 (by decide +kernel)) (Block.ok.part holds19_6 0 327 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 14 3994) (Block.part data19_5 0 180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 14 3994 (by decide +kernel)) (Block.ok.part holds19_5 0 180 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3881 127) (Block.add data19_3 (Block.part data19_4 0 14)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3881 127 (by decide +kernel)) (Block.ok.add holds19_3 (Block.ok.part holds19_4 0 14 (by decide +kernel))))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3702 307) (Block.part data19_2 0 3881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3702 307 (by decide +kernel)) (Block.ok.part holds19_2 0 3881 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3741 267) (Block.part data19_1 0 3702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3741 267 (by decide +kernel)) (Block.ok.part holds19_1 0 3702 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3741)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3741 (by decide +kernel))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_44 2692 1286) data18_45)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 2692 1286 (by decide +kernel)) holds18_45)

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_43 1626 2352) (Block.part data18_44 0 2692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 1626 2352 (by decide +kernel)) (Block.ok.part holds18_44 0 2692 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_42 440 3538) (Block.part data18_43 0 1626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 440 3538 (by decide +kernel)) (Block.ok.part holds18_43 0 1626 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_40 3224 754) (Block.add data18_41 (Block.part data18_42 0 440)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 3224 754 (by decide +kernel)) (Block.ok.add holds18_41 (Block.ok.part holds18_42 0 440 (by decide +kernel))))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_39 1942 2036) (Block.part data18_40 0 3224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 1942 2036 (by decide +kernel)) (Block.ok.part holds18_40 0 3224 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_38 736 3242) (Block.part data18_39 0 1942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 736 3242 (by decide +kernel)) (Block.ok.part holds18_39 0 1942 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_36 3367 611) (Block.add data18_37 (Block.part data18_38 0 736)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 3367 611 (by decide +kernel)) (Block.ok.add holds18_37 (Block.ok.part holds18_38 0 736 (by decide +kernel))))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_35 2264 1714) (Block.part data18_36 0 3367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 2264 1714 (by decide +kernel)) (Block.ok.part holds18_36 0 3367 (by decide +kernel)))
