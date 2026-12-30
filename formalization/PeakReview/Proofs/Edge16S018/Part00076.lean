module

public import PeakReview.Proofs.Edge16S018.Part00069

/-! Terminal root 16. The kernel checks every transition on 164,604 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 3338 644) (Block.add data18_9 (Block.part data18_10 0 289)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3338 644 (by decide +kernel)) (Block.ok.add holds18_9 (Block.ok.part holds18_10 0 289 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 2286 1695) (Block.part data18_8 0 3338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2286 1695 (by decide +kernel)) (Block.ok.part holds18_8 0 3338 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 1162 2820) (Block.part data18_7 0 2286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1162 2820 (by decide +kernel)) (Block.ok.part holds18_7 0 2286 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 125 3856) (Block.part data18_6 0 1162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 125 3856 (by decide +kernel)) (Block.ok.part holds18_6 0 1162 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3138 843) (Block.add data18_4 (Block.part data18_5 0 125)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3138 843 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 125 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2189 1793) (Block.part data18_3 0 3138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2189 1793 (by decide +kernel)) (Block.ok.part holds18_3 0 3138 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1096 2885) (Block.part data18_2 0 2189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1096 2885 (by decide +kernel)) (Block.ok.part holds18_2 0 2189 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1096 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_35 2657 1293) data17_36)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 2657 1293 (by decide +kernel)) holds17_36)

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_34 1340 2610) (Block.part data17_35 0 2657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 1340 2610 (by decide +kernel)) (Block.ok.part holds17_35 0 2657 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_33 134 3816) (Block.part data17_34 0 1340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 134 3816 (by decide +kernel)) (Block.ok.part holds17_34 0 1340 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_31 2936 1014) (Block.add data17_32 (Block.part data17_33 0 134)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 2936 1014 (by decide +kernel)) (Block.ok.add holds17_32 (Block.ok.part holds17_33 0 134 (by decide +kernel))))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_30 1715 2235) (Block.part data17_31 0 2936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 1715 2235 (by decide +kernel)) (Block.ok.part holds17_31 0 2936 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_29 487 3463) (Block.part data17_30 0 1715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 487 3463 (by decide +kernel)) (Block.ok.part holds17_30 0 1715 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_27 3253 697) (Block.add data17_28 (Block.part data17_29 0 487)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 3253 697 (by decide +kernel)) (Block.ok.add holds17_28 (Block.ok.part holds17_29 0 487 (by decide +kernel))))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_26 2053 1897) (Block.part data17_27 0 3253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 2053 1897 (by decide +kernel)) (Block.ok.part holds17_27 0 3253 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_25 789 3161) (Block.part data17_26 0 2053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 789 3161 (by decide +kernel)) (Block.ok.part holds17_26 0 2053 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_23 3505 445) (Block.add data17_24 (Block.part data17_25 0 789)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3505 445 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 789 (by decide +kernel))))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_22 2302 1648) (Block.part data17_23 0 3505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 2302 1648 (by decide +kernel)) (Block.ok.part holds17_23 0 3505 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 1097 2853) (Block.part data17_22 0 2302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 1097 2853 (by decide +kernel)) (Block.ok.part holds17_22 0 2302 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_19 3855 95) (Block.add data17_20 (Block.part data17_21 0 1097)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 3855 95 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 1097 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_18 2819 1131) (Block.part data17_19 0 3855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 2819 1131 (by decide +kernel)) (Block.ok.part holds17_19 0 3855 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 1881 2069) (Block.part data17_18 0 2819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1881 2069 (by decide +kernel)) (Block.ok.part holds17_18 0 2819 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 1032 2919) (Block.part data17_17 0 1881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1032 2919 (by decide +kernel)) (Block.ok.part holds17_17 0 1881 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 3936 14) (Block.add data17_15 (Block.part data17_16 0 1032)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 3936 14 (by decide +kernel)) (Block.ok.add holds17_15 (Block.ok.part holds17_16 0 1032 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 3070 880) (Block.part data17_14 0 3936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 3070 880 (by decide +kernel)) (Block.ok.part holds17_14 0 3936 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 2070 1881) (Block.part data17_13 0 3070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 2070 1881 (by decide +kernel)) (Block.ok.part holds17_13 0 3070 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 1061 2889) (Block.part data17_12 0 2070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 1061 2889 (by decide +kernel)) (Block.ok.part holds17_12 0 2070 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 134 3816) (Block.part data17_11 0 1061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 134 3816 (by decide +kernel)) (Block.ok.part holds17_11 0 1061 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 3074 877) (Block.add data17_9 (Block.part data17_10 0 134)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3074 877 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 134 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 2103 1847) (Block.part data17_8 0 3074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2103 1847 (by decide +kernel)) (Block.ok.part holds17_8 0 3074 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 1133 2817) (Block.part data17_7 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1133 2817 (by decide +kernel)) (Block.ok.part holds17_7 0 2103 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 146 3804) (Block.part data17_6 0 1133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 146 3804 (by decide +kernel)) (Block.ok.part holds17_6 0 1133 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3230 720) (Block.add data17_4 (Block.part data17_5 0 146)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3230 720 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 146 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2287 1663) (Block.part data17_3 0 3230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2287 1663 (by decide +kernel)) (Block.ok.part holds17_3 0 3230 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1183 2767) (Block.part data17_2 0 2287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1183 2767 (by decide +kernel)) (Block.ok.part holds17_2 0 2287 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1183 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_27 2173 1747) data16_28)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 2173 1747 (by decide +kernel)) holds16_28)

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_26 596 3324) (Block.part data16_27 0 2173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 596 3324 (by decide +kernel)) (Block.ok.part holds16_27 0 2173 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_24 2900 1020) (Block.add data16_25 (Block.part data16_26 0 596)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2900 1020 (by decide +kernel)) (Block.ok.add holds16_25 (Block.ok.part holds16_26 0 596 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_23 1226 2694) (Block.part data16_24 0 2900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 1226 2694 (by decide +kernel)) (Block.ok.part holds16_24 0 2900 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 3463 457) (Block.add data16_22 (Block.part data16_23 0 1226)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 3463 457 (by decide +kernel)) (Block.ok.add holds16_22 (Block.ok.part holds16_23 0 1226 (by decide +kernel))))
