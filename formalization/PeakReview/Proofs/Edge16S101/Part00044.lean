module

public import PeakReview.Proofs.Edge16S101.Part00037

/-! Terminal root 16. The kernel checks every transition on 167,985 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_47 724 3307) (Block.part data19_48 0 2267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 724 3307 (by decide +kernel)) (Block.ok.part holds19_48 0 2267 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_45 3445 585) (Block.add data19_46 (Block.part data19_47 0 724)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 3445 585 (by decide +kernel)) (Block.ok.add holds19_46 (Block.ok.part holds19_47 0 724 (by decide +kernel))))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_44 2031 2000) (Block.part data19_45 0 3445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 2031 2000 (by decide +kernel)) (Block.ok.part holds19_45 0 3445 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_43 744 3287) (Block.part data19_44 0 2031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 744 3287 (by decide +kernel)) (Block.ok.part holds19_44 0 2031 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_41 3405 626) (Block.add data19_42 (Block.part data19_43 0 744)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 3405 626 (by decide +kernel)) (Block.ok.add holds19_42 (Block.ok.part holds19_43 0 744 (by decide +kernel))))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_40 2024 2007) (Block.part data19_41 0 3405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 2024 2007 (by decide +kernel)) (Block.ok.part holds19_41 0 3405 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_39 607 3424) (Block.part data19_40 0 2024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 607 3424 (by decide +kernel)) (Block.ok.part holds19_40 0 2024 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_37 3070 961) (Block.add data19_38 (Block.part data19_39 0 607)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 3070 961 (by decide +kernel)) (Block.ok.add holds19_38 (Block.ok.part holds19_39 0 607 (by decide +kernel))))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_36 1640 2391) (Block.part data19_37 0 3070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 1640 2391 (by decide +kernel)) (Block.ok.part holds19_37 0 3070 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_35 354 3677) (Block.part data19_36 0 1640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 354 3677 (by decide +kernel)) (Block.ok.part holds19_36 0 1640 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_33 3101 930) (Block.add data19_34 (Block.part data19_35 0 354)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 3101 930 (by decide +kernel)) (Block.ok.add holds19_34 (Block.ok.part holds19_35 0 354 (by decide +kernel))))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_32 1587 2444) (Block.part data19_33 0 3101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 1587 2444 (by decide +kernel)) (Block.ok.part holds19_33 0 3101 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_31 75 3956) (Block.part data19_32 0 1587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 75 3956 (by decide +kernel)) (Block.ok.part holds19_32 0 1587 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_29 2780 1251) (Block.add data19_30 (Block.part data19_31 0 75)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2780 1251 (by decide +kernel)) (Block.ok.add holds19_30 (Block.ok.part holds19_31 0 75 (by decide +kernel))))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_28 1588 2443) (Block.part data19_29 0 2780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1588 2443 (by decide +kernel)) (Block.ok.part holds19_29 0 2780 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_27 294 3737) (Block.part data19_28 0 1588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 294 3737 (by decide +kernel)) (Block.ok.part holds19_28 0 1588 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_25 3062 969) (Block.add data19_26 (Block.part data19_27 0 294)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3062 969 (by decide +kernel)) (Block.ok.add holds19_26 (Block.ok.part holds19_27 0 294 (by decide +kernel))))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_24 1816 2215) (Block.part data19_25 0 3062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 1816 2215 (by decide +kernel)) (Block.ok.part holds19_25 0 3062 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_23 720 3311) (Block.part data19_24 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 720 3311 (by decide +kernel)) (Block.ok.part holds19_24 0 1816 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_21 3594 437) (Block.add data19_22 (Block.part data19_23 0 720)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3594 437 (by decide +kernel)) (Block.ok.add holds19_22 (Block.ok.part holds19_23 0 720 (by decide +kernel))))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_20 2457 1574) (Block.part data19_21 0 3594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2457 1574 (by decide +kernel)) (Block.ok.part holds19_21 0 3594 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_19 1314 2717) (Block.part data19_20 0 2457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1314 2717 (by decide +kernel)) (Block.ok.part holds19_20 0 2457 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_18 185 3846) (Block.part data19_19 0 1314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 185 3846 (by decide +kernel)) (Block.ok.part holds19_19 0 1314 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_16 3151 880) (Block.add data19_17 (Block.part data19_18 0 185)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 3151 880 (by decide +kernel)) (Block.ok.add holds19_17 (Block.ok.part holds19_18 0 185 (by decide +kernel))))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_15 2077 1953) (Block.part data19_16 0 3151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2077 1953 (by decide +kernel)) (Block.ok.part holds19_16 0 3151 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_14 878 3153) (Block.part data19_15 0 2077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 878 3153 (by decide +kernel)) (Block.ok.part holds19_15 0 2077 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_12 3612 419) (Block.add data19_13 (Block.part data19_14 0 878)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 3612 419 (by decide +kernel)) (Block.ok.add holds19_13 (Block.ok.part holds19_14 0 878 (by decide +kernel))))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_11 2189 1842) (Block.part data19_12 0 3612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2189 1842 (by decide +kernel)) (Block.ok.part holds19_12 0 3612 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_10 948 3083) (Block.part data19_11 0 2189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 948 3083 (by decide +kernel)) (Block.ok.part holds19_11 0 2189 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 3780 251) (Block.add data19_9 (Block.part data19_10 0 948)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3780 251 (by decide +kernel)) (Block.ok.add holds19_9 (Block.ok.part holds19_10 0 948 (by decide +kernel))))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 2534 1497) (Block.part data19_8 0 3780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2534 1497 (by decide +kernel)) (Block.ok.part holds19_8 0 3780 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 1280 2751) (Block.part data19_7 0 2534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1280 2751 (by decide +kernel)) (Block.ok.part holds19_7 0 2534 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_5 172 3859) (Block.part data19_6 0 1280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 172 3859 (by decide +kernel)) (Block.ok.part holds19_6 0 1280 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 3248 783) (Block.add data19_4 (Block.part data19_5 0 172)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3248 783 (by decide +kernel)) (Block.ok.add holds19_4 (Block.ok.part holds19_5 0 172 (by decide +kernel))))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 2248 1783) (Block.part data19_3 0 3248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2248 1783 (by decide +kernel)) (Block.ok.part holds19_3 0 3248 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 1126 2905) (Block.part data19_2 0 2248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1126 2905 (by decide +kernel)) (Block.ok.part holds19_2 0 2248 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 1126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 1126 (by decide +kernel)))

theorem holds17_84 : Block.ok 16 data17_84 :=
  Block.pass (b := (Block.add (Block.part data18_113 2642 1357) data18_114)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_113 2642 1357 (by decide +kernel)) holds18_114)

theorem holds17_83 : Block.ok 16 data17_83 :=
  Block.pass (b := (Block.add (Block.part data18_112 1132 2866) (Block.part data18_113 0 2642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_112 1132 2866 (by decide +kernel)) (Block.ok.part holds18_113 0 2642 (by decide +kernel)))

theorem holds17_82 : Block.ok 16 data17_82 :=
  Block.pass (b := (Block.add (Block.part data18_110 3626 373) (Block.add data18_111 (Block.part data18_112 0 1132)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_110 3626 373 (by decide +kernel)) (Block.ok.add holds18_111 (Block.ok.part holds18_112 0 1132 (by decide +kernel))))

theorem holds17_81 : Block.ok 16 data17_81 :=
  Block.pass (b := (Block.add (Block.part data18_109 2142 1856) (Block.part data18_110 0 3626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_109 2142 1856 (by decide +kernel)) (Block.ok.part holds18_110 0 3626 (by decide +kernel)))

theorem holds17_80 : Block.ok 16 data17_80 :=
  Block.pass (b := (Block.add (Block.part data18_108 581 3418) (Block.part data18_109 0 2142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_108 581 3418 (by decide +kernel)) (Block.ok.part holds18_109 0 2142 (by decide +kernel)))
