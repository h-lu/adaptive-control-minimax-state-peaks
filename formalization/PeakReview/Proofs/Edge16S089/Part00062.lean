module

public import PeakReview.Proofs.Edge16S089.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,226 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_26 1268 2724) (Block.part data19_27 0 2035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 1268 2724 (by decide +kernel)) (Block.ok.part holds19_27 0 2035 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_25 645 3346) (Block.part data19_26 0 1268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 645 3346 (by decide +kernel)) (Block.ok.part holds19_26 0 1268 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_24 46 3946) (Block.part data19_25 0 645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 46 3946 (by decide +kernel)) (Block.ok.part holds19_25 0 645 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_22 3360 632) (Block.add data19_23 (Block.part data19_24 0 46)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3360 632 (by decide +kernel)) (Block.ok.add holds19_23 (Block.ok.part holds19_24 0 46 (by decide +kernel))))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 2663 1328) (Block.part data19_22 0 3360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2663 1328 (by decide +kernel)) (Block.ok.part holds19_22 0 3360 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_20 2139 1853) (Block.part data19_21 0 2663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2139 1853 (by decide +kernel)) (Block.ok.part holds19_21 0 2663 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_19 1516 2476) (Block.part data19_20 0 2139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1516 2476 (by decide +kernel)) (Block.ok.part holds19_20 0 2139 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_18 893 3099) (Block.part data19_19 0 1516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 893 3099 (by decide +kernel)) (Block.ok.part holds19_19 0 1516 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_17 240 3752) (Block.part data19_18 0 893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 240 3752 (by decide +kernel)) (Block.ok.part holds19_18 0 893 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_15 3677 315) (Block.add data19_16 (Block.part data19_17 0 240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3677 315 (by decide +kernel)) (Block.ok.add holds19_16 (Block.ok.part holds19_17 0 240 (by decide +kernel))))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_14 3104 888) (Block.part data19_15 0 3677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3104 888 (by decide +kernel)) (Block.ok.part holds19_15 0 3677 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 2574 1418) (Block.part data19_14 0 3104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2574 1418 (by decide +kernel)) (Block.ok.part holds19_14 0 3104 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 2067 1924) (Block.part data19_13 0 2574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2067 1924 (by decide +kernel)) (Block.ok.part holds19_13 0 2574 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 1414 2578) (Block.part data19_12 0 2067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1414 2578 (by decide +kernel)) (Block.ok.part holds19_12 0 2067 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 895 3097) (Block.part data19_11 0 1414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 895 3097 (by decide +kernel)) (Block.ok.part holds19_11 0 1414 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 265 3727) (Block.part data19_10 0 895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 265 3727 (by decide +kernel)) (Block.ok.part holds19_10 0 895 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 3743 249) (Block.add data19_8 (Block.part data19_9 0 265)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3743 249 (by decide +kernel)) (Block.ok.add holds19_8 (Block.ok.part holds19_9 0 265 (by decide +kernel))))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 3151 841) (Block.part data19_7 0 3743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3151 841 (by decide +kernel)) (Block.ok.part holds19_7 0 3743 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 2480 1512) (Block.part data19_6 0 3151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2480 1512 (by decide +kernel)) (Block.ok.part holds19_6 0 3151 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 1900 2091) (Block.part data19_5 0 2480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1900 2091 (by decide +kernel)) (Block.ok.part holds19_5 0 2480 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1356 2636) (Block.part data19_4 0 1900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1356 2636 (by decide +kernel)) (Block.ok.part holds19_4 0 1900 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 839 3153) (Block.part data19_3 0 1356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 839 3153 (by decide +kernel)) (Block.ok.part holds19_3 0 1356 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 391 3601) (Block.part data19_2 0 839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 391 3601 (by decide +kernel)) (Block.ok.part holds19_2 0 839 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 391 (by decide +kernel)))

theorem holds17_54 : Block.ok 16 data17_54 :=
  Block.pass (b := (Block.add (Block.part data18_70 2674 1332) data18_71)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_70 2674 1332 (by decide +kernel)) holds18_71)

theorem holds17_53 : Block.ok 16 data17_53 :=
  Block.pass (b := (Block.add (Block.part data18_69 1401 2606) (Block.part data18_70 0 2674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_69 1401 2606 (by decide +kernel)) (Block.ok.part holds18_70 0 2674 (by decide +kernel)))

theorem holds17_52 : Block.ok 16 data17_52 :=
  Block.pass (b := (Block.add (Block.part data18_68 134 3872) (Block.part data18_69 0 1401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_68 134 3872 (by decide +kernel)) (Block.ok.part holds18_69 0 1401 (by decide +kernel)))

theorem holds17_51 : Block.ok 16 data17_51 :=
  Block.pass (b := (Block.add (Block.part data18_66 2796 1210) (Block.add data18_67 (Block.part data18_68 0 134)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_66 2796 1210 (by decide +kernel)) (Block.ok.add holds18_67 (Block.ok.part holds18_68 0 134 (by decide +kernel))))

theorem holds17_50 : Block.ok 16 data17_50 :=
  Block.pass (b := (Block.add (Block.part data18_65 1542 2464) (Block.part data18_66 0 2796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_65 1542 2464 (by decide +kernel)) (Block.ok.part holds18_66 0 2796 (by decide +kernel)))

theorem holds17_49 : Block.ok 16 data17_49 :=
  Block.pass (b := (Block.add (Block.part data18_64 191 3816) (Block.part data18_65 0 1542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_64 191 3816 (by decide +kernel)) (Block.ok.part holds18_65 0 1542 (by decide +kernel)))

theorem holds17_48 : Block.ok 16 data17_48 :=
  Block.pass (b := (Block.add (Block.part data18_62 2908 1099) (Block.add data18_63 (Block.part data18_64 0 191)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_62 2908 1099 (by decide +kernel)) (Block.ok.add holds18_63 (Block.ok.part holds18_64 0 191 (by decide +kernel))))

theorem holds17_47 : Block.ok 16 data17_47 :=
  Block.pass (b := (Block.add (Block.part data18_61 1590 2416) (Block.part data18_62 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_61 1590 2416 (by decide +kernel)) (Block.ok.part holds18_62 0 2908 (by decide +kernel)))

theorem holds17_46 : Block.ok 16 data17_46 :=
  Block.pass (b := (Block.add (Block.part data18_60 299 3707) (Block.part data18_61 0 1590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_60 299 3707 (by decide +kernel)) (Block.ok.part holds18_61 0 1590 (by decide +kernel)))

theorem holds17_45 : Block.ok 16 data17_45 :=
  Block.pass (b := (Block.add (Block.part data18_58 2986 1020) (Block.add data18_59 (Block.part data18_60 0 299)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_58 2986 1020 (by decide +kernel)) (Block.ok.add holds18_59 (Block.ok.part holds18_60 0 299 (by decide +kernel))))

theorem holds17_44 : Block.ok 16 data17_44 :=
  Block.pass (b := (Block.add (Block.part data18_57 1657 2350) (Block.part data18_58 0 2986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_57 1657 2350 (by decide +kernel)) (Block.ok.part holds18_58 0 2986 (by decide +kernel)))

theorem holds17_43 : Block.ok 16 data17_43 :=
  Block.pass (b := (Block.add (Block.part data18_56 304 3702) (Block.part data18_57 0 1657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_56 304 3702 (by decide +kernel)) (Block.ok.part holds18_57 0 1657 (by decide +kernel)))

theorem holds17_42 : Block.ok 16 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_54 2917 1089) (Block.add data18_55 (Block.part data18_56 0 304)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_54 2917 1089 (by decide +kernel)) (Block.ok.add holds18_55 (Block.ok.part holds18_56 0 304 (by decide +kernel))))

theorem holds17_41 : Block.ok 16 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_53 1564 2442) (Block.part data18_54 0 2917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 1564 2442 (by decide +kernel)) (Block.ok.part holds18_54 0 2917 (by decide +kernel)))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_52 265 3742) (Block.part data18_53 0 1564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 265 3742 (by decide +kernel)) (Block.ok.part holds18_53 0 1564 (by decide +kernel)))

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_50 2902 1105) (Block.add data18_51 (Block.part data18_52 0 265)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_50 2902 1105 (by decide +kernel)) (Block.ok.add holds18_51 (Block.ok.part holds18_52 0 265 (by decide +kernel))))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_49 1582 2424) (Block.part data18_50 0 2902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 1582 2424 (by decide +kernel)) (Block.ok.part holds18_50 0 2902 (by decide +kernel)))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_48 387 3619) (Block.part data18_49 0 1582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 387 3619 (by decide +kernel)) (Block.ok.part holds18_49 0 1582 (by decide +kernel)))
