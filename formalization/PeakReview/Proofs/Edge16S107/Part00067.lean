module

public import PeakReview.Proofs.Edge16S107.Part00060

/-! Terminal root 16. The kernel checks every transition on 168,238 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_56 : Block.ok 16 data17_56 :=
  Block.pass (b := (Block.add (Block.part data18_75 2065 1927) (Block.part data18_76 0 3509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_75 2065 1927 (by decide +kernel)) (Block.ok.part holds18_76 0 3509 (by decide +kernel)))

theorem holds17_55 : Block.ok 16 data17_55 :=
  Block.pass (b := (Block.add (Block.part data18_74 671 3320) (Block.part data18_75 0 2065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_74 671 3320 (by decide +kernel)) (Block.ok.part holds18_75 0 2065 (by decide +kernel)))

theorem holds17_54 : Block.ok 16 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_72 3134 857) (Block.add data18_73 (Block.part data18_74 0 671)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_72 3134 857 (by decide +kernel)) (Block.ok.add holds18_73 (Block.ok.part holds18_74 0 671 (by decide +kernel))))

theorem holds17_53 : Block.ok 16 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_71 1686 2306) (Block.part data18_72 0 3134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_71 1686 2306 (by decide +kernel)) (Block.ok.part holds18_72 0 3134 (by decide +kernel)))

theorem holds17_52 : Block.ok 16 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_70 351 3641) (Block.part data18_71 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_70 351 3641 (by decide +kernel)) (Block.ok.part holds18_71 0 1686 (by decide +kernel)))

theorem holds17_51 : Block.ok 16 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_68 2805 1187) (Block.add data18_69 (Block.part data18_70 0 351)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_68 2805 1187 (by decide +kernel)) (Block.ok.add holds18_69 (Block.ok.part holds18_70 0 351 (by decide +kernel))))

theorem holds17_50 : Block.ok 16 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_67 1196 2795) (Block.part data18_68 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_67 1196 2795 (by decide +kernel)) (Block.ok.part holds18_68 0 2805 (by decide +kernel)))

theorem holds17_49 : Block.ok 16 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_65 3644 347) (Block.add data18_66 (Block.part data18_67 0 1196)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_65 3644 347 (by decide +kernel)) (Block.ok.add holds18_66 (Block.ok.part holds18_67 0 1196 (by decide +kernel))))

theorem holds17_48 : Block.ok 16 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_64 2005 1987) (Block.part data18_65 0 3644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_64 2005 1987 (by decide +kernel)) (Block.ok.part holds18_65 0 3644 (by decide +kernel)))

theorem holds17_47 : Block.ok 16 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_63 259 3733) (Block.part data18_64 0 2005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_63 259 3733 (by decide +kernel)) (Block.ok.part holds18_64 0 2005 (by decide +kernel)))

theorem holds17_46 : Block.ok 16 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_61 2579 1413) (Block.add data18_62 (Block.part data18_63 0 259)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_61 2579 1413 (by decide +kernel)) (Block.ok.add holds18_62 (Block.ok.part holds18_63 0 259 (by decide +kernel))))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_60 878 3113) (Block.part data18_61 0 2579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_60 878 3113 (by decide +kernel)) (Block.ok.part holds18_61 0 2579 (by decide +kernel)))

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_58 3217 774) (Block.add data18_59 (Block.part data18_60 0 878)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_58 3217 774 (by decide +kernel)) (Block.ok.add holds18_59 (Block.ok.part holds18_60 0 878 (by decide +kernel))))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_57 1555 2437) (Block.part data18_58 0 3217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 1555 2437 (by decide +kernel)) (Block.ok.part holds18_58 0 3217 (by decide +kernel)))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_55 3851 140) (Block.add data18_56 (Block.part data18_57 0 1555)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_55 3851 140 (by decide +kernel)) (Block.ok.add holds18_56 (Block.ok.part holds18_57 0 1555 (by decide +kernel))))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_54 2166 1826) (Block.part data18_55 0 3851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 2166 1826 (by decide +kernel)) (Block.ok.part holds18_55 0 3851 (by decide +kernel)))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_53 439 3552) (Block.part data18_54 0 2166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 439 3552 (by decide +kernel)) (Block.ok.part holds18_54 0 2166 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_51 2716 1275) (Block.add data18_52 (Block.part data18_53 0 439)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_51 2716 1275 (by decide +kernel)) (Block.ok.add holds18_52 (Block.ok.part holds18_53 0 439 (by decide +kernel))))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_50 804 3188) (Block.part data18_51 0 2716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 804 3188 (by decide +kernel)) (Block.ok.part holds18_51 0 2716 (by decide +kernel)))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_48 3202 789) (Block.add data18_49 (Block.part data18_50 0 804)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 3202 789 (by decide +kernel)) (Block.ok.add holds18_49 (Block.ok.part holds18_50 0 804 (by decide +kernel))))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_47 1536 2456) (Block.part data18_48 0 3202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 1536 2456 (by decide +kernel)) (Block.ok.part holds18_48 0 3202 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_45 3776 216) (Block.add data18_46 (Block.part data18_47 0 1536)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 3776 216 (by decide +kernel)) (Block.ok.add holds18_46 (Block.ok.part holds18_47 0 1536 (by decide +kernel))))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_44 2137 1854) (Block.part data18_45 0 3776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 2137 1854 (by decide +kernel)) (Block.ok.part holds18_45 0 3776 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_43 464 3528) (Block.part data18_44 0 2137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_43 464 3528 (by decide +kernel)) (Block.ok.part holds18_44 0 2137 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_41 2790 1201) (Block.add data18_42 (Block.part data18_43 0 464)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 2790 1201 (by decide +kernel)) (Block.ok.add holds18_42 (Block.ok.part holds18_43 0 464 (by decide +kernel))))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_40 1268 2724) (Block.part data18_41 0 2790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 1268 2724 (by decide +kernel)) (Block.ok.part holds18_41 0 2790 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_38 3705 287) (Block.add data18_39 (Block.part data18_40 0 1268)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 3705 287 (by decide +kernel)) (Block.ok.add holds18_39 (Block.ok.part holds18_40 0 1268 (by decide +kernel))))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_37 2197 1794) (Block.part data18_38 0 3705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 2197 1794 (by decide +kernel)) (Block.ok.part holds18_38 0 3705 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_36 784 3208) (Block.part data18_37 0 2197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 784 3208 (by decide +kernel)) (Block.ok.part holds18_37 0 2197 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_34 3377 614) (Block.add data18_35 (Block.part data18_36 0 784)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 3377 614 (by decide +kernel)) (Block.ok.add holds18_35 (Block.ok.part holds18_36 0 784 (by decide +kernel))))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_33 2024 1968) (Block.part data18_34 0 3377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 2024 1968 (by decide +kernel)) (Block.ok.part holds18_34 0 3377 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_32 912 3079) (Block.part data18_33 0 2024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 912 3079 (by decide +kernel)) (Block.ok.part holds18_33 0 2024 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_30 3590 401) (Block.add data18_31 (Block.part data18_32 0 912)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 3590 401 (by decide +kernel)) (Block.ok.add holds18_31 (Block.ok.part holds18_32 0 912 (by decide +kernel))))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_29 2350 1642) (Block.part data18_30 0 3590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 2350 1642 (by decide +kernel)) (Block.ok.part holds18_30 0 3590 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_28 990 3002) (Block.part data18_29 0 2350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 990 3002 (by decide +kernel)) (Block.ok.part holds18_29 0 2350 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_26 3611 381) (Block.add data18_27 (Block.part data18_28 0 990)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 3611 381 (by decide +kernel)) (Block.ok.add holds18_27 (Block.ok.part holds18_28 0 990 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_25 2395 1596) (Block.part data18_26 0 3611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 2395 1596 (by decide +kernel)) (Block.ok.part holds18_26 0 3611 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_24 1378 2614) (Block.part data18_25 0 2395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 1378 2614 (by decide +kernel)) (Block.ok.part holds18_25 0 2395 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_23 107 3884) (Block.part data18_24 0 1378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 107 3884 (by decide +kernel)) (Block.ok.part holds18_24 0 1378 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 2997 995) (Block.add data18_22 (Block.part data18_23 0 107)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2997 995 (by decide +kernel)) (Block.ok.add holds18_22 (Block.ok.part holds18_23 0 107 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 1755 2236) (Block.part data18_21 0 2997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1755 2236 (by decide +kernel)) (Block.ok.part holds18_21 0 2997 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_19 471 3521) (Block.part data18_20 0 1755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 471 3521 (by decide +kernel)) (Block.ok.part holds18_20 0 1755 (by decide +kernel)))
