module

public import PeakReview.Proofs.Edge16S108.Part00055

/-! Terminal root 16. The kernel checks every transition on 166,809 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S108
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 3426 580) (Block.part data20_6 0 3810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3426 580 (by decide +kernel)) (Block.ok.part holds20_6 0 3810 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 2777 1230) (Block.part data20_5 0 3426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2777 1230 (by decide +kernel)) (Block.ok.part holds20_5 0 3426 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 2124 1883) (Block.part data20_4 0 2777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2124 1883 (by decide +kernel)) (Block.ok.part holds20_4 0 2777 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 1432 2574) (Block.part data20_3 0 2124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1432 2574 (by decide +kernel)) (Block.ok.part holds20_3 0 2124 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 716 3291) (Block.part data20_2 0 1432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 716 3291 (by decide +kernel)) (Block.ok.part holds20_2 0 1432 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 716 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_52 3909 90) data19_53)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 3909 90 (by decide +kernel)) holds19_53)

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_51 3660 339) (Block.part data19_52 0 3909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 3660 339 (by decide +kernel)) (Block.ok.part holds19_52 0 3909 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_50 3228 771) (Block.part data19_51 0 3660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 3228 771 (by decide +kernel)) (Block.ok.part holds19_51 0 3660 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_49 2890 1109) (Block.part data19_50 0 3228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 2890 1109 (by decide +kernel)) (Block.ok.part holds19_50 0 3228 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_48 2677 1322) (Block.part data19_49 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 2677 1322 (by decide +kernel)) (Block.ok.part holds19_49 0 2890 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_47 2362 1637) (Block.part data19_48 0 2677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 2362 1637 (by decide +kernel)) (Block.ok.part holds19_48 0 2677 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_46 1953 2046) (Block.part data19_47 0 2362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 1953 2046 (by decide +kernel)) (Block.ok.part holds19_47 0 2362 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_45 1463 2536) (Block.part data19_46 0 1953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 1463 2536 (by decide +kernel)) (Block.ok.part holds19_46 0 1953 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_44 925 3074) (Block.part data19_45 0 1463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 925 3074 (by decide +kernel)) (Block.ok.part holds19_45 0 1463 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_43 332 3667) (Block.part data19_44 0 925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 332 3667 (by decide +kernel)) (Block.ok.part holds19_44 0 925 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_41 3687 312) (Block.add data19_42 (Block.part data19_43 0 332)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 3687 312 (by decide +kernel)) (Block.ok.add holds19_42 (Block.ok.part holds19_43 0 332 (by decide +kernel))))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_40 3054 944) (Block.part data19_41 0 3687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 3054 944 (by decide +kernel)) (Block.ok.part holds19_41 0 3687 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_39 2399 1600) (Block.part data19_40 0 3054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 2399 1600 (by decide +kernel)) (Block.ok.part holds19_40 0 3054 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_38 1779 2220) (Block.part data19_39 0 2399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 1779 2220 (by decide +kernel)) (Block.ok.part holds19_39 0 2399 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_37 1199 2800) (Block.part data19_38 0 1779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 1199 2800 (by decide +kernel)) (Block.ok.part holds19_38 0 1779 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_36 560 3439) (Block.part data19_37 0 1199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 560 3439 (by decide +kernel)) (Block.ok.part holds19_37 0 1199 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_34 3882 117) (Block.add data19_35 (Block.part data19_36 0 560)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 3882 117 (by decide +kernel)) (Block.ok.add holds19_35 (Block.ok.part holds19_36 0 560 (by decide +kernel))))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_33 3154 845) (Block.part data19_34 0 3882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 3154 845 (by decide +kernel)) (Block.ok.part holds19_34 0 3882 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_32 2418 1581) (Block.part data19_33 0 3154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 2418 1581 (by decide +kernel)) (Block.ok.part holds19_33 0 3154 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_31 1614 2385) (Block.part data19_32 0 2418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 1614 2385 (by decide +kernel)) (Block.ok.part holds19_32 0 2418 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_30 771 3228) (Block.part data19_31 0 1614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 771 3228 (by decide +kernel)) (Block.ok.part holds19_31 0 1614 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_28 3844 155) (Block.add data19_29 (Block.part data19_30 0 771)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 3844 155 (by decide +kernel)) (Block.ok.add holds19_29 (Block.ok.part holds19_30 0 771 (by decide +kernel))))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_27 2788 1210) (Block.part data19_28 0 3844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 2788 1210 (by decide +kernel)) (Block.ok.part holds19_28 0 3844 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_26 1732 2267) (Block.part data19_27 0 2788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 1732 2267 (by decide +kernel)) (Block.ok.part holds19_27 0 2788 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_25 741 3258) (Block.part data19_26 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 741 3258 (by decide +kernel)) (Block.ok.part holds19_26 0 1732 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_23 3756 243) (Block.add data19_24 (Block.part data19_25 0 741)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3756 243 (by decide +kernel)) (Block.ok.add holds19_24 (Block.ok.part holds19_25 0 741 (by decide +kernel))))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_22 2716 1283) (Block.part data19_23 0 3756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 2716 1283 (by decide +kernel)) (Block.ok.part holds19_23 0 3756 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_21 1804 2195) (Block.part data19_22 0 2716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1804 2195 (by decide +kernel)) (Block.ok.part holds19_22 0 2716 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_20 799 3200) (Block.part data19_21 0 1804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 799 3200 (by decide +kernel)) (Block.ok.part holds19_21 0 1804 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_18 3860 139) (Block.add data19_19 (Block.part data19_20 0 799)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 3860 139 (by decide +kernel)) (Block.ok.add holds19_19 (Block.ok.part holds19_20 0 799 (by decide +kernel))))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_17 2859 1140) (Block.part data19_18 0 3860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2859 1140 (by decide +kernel)) (Block.ok.part holds19_18 0 3860 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_16 1834 2165) (Block.part data19_17 0 2859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1834 2165 (by decide +kernel)) (Block.ok.part holds19_17 0 2859 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_15 800 3199) (Block.part data19_16 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 800 3199 (by decide +kernel)) (Block.ok.part holds19_16 0 1834 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_13 3797 201) (Block.add data19_14 (Block.part data19_15 0 800)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3797 201 (by decide +kernel)) (Block.ok.add holds19_14 (Block.ok.part holds19_15 0 800 (by decide +kernel))))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_12 2798 1201) (Block.part data19_13 0 3797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2798 1201 (by decide +kernel)) (Block.ok.part holds19_13 0 3797 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_11 1823 2176) (Block.part data19_12 0 2798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1823 2176 (by decide +kernel)) (Block.ok.part holds19_12 0 2798 (by decide +kernel)))
