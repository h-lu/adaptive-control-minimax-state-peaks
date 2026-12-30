module

public import PeakReview.Proofs.Edge16S054.Part00061

/-! Terminal root 16. The kernel checks every transition on 167,213 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 390 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_40 3059 916) data18_41)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 3059 916 (by decide +kernel)) holds18_41)

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_39 1986 1989) (Block.part data18_40 0 3059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 1986 1989 (by decide +kernel)) (Block.ok.part holds18_40 0 3059 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_38 813 3162) (Block.part data18_39 0 1986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 813 3162 (by decide +kernel)) (Block.ok.part holds18_39 0 1986 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_36 3575 400) (Block.add data18_37 (Block.part data18_38 0 813)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 3575 400 (by decide +kernel)) (Block.ok.add holds18_37 (Block.ok.part holds18_38 0 813 (by decide +kernel))))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_35 2311 1663) (Block.part data18_36 0 3575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 2311 1663 (by decide +kernel)) (Block.ok.part holds18_36 0 3575 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_34 1088 2887) (Block.part data18_35 0 2311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1088 2887 (by decide +kernel)) (Block.ok.part holds18_35 0 2311 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_32 3837 138) (Block.add data18_33 (Block.part data18_34 0 1088)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 3837 138 (by decide +kernel)) (Block.ok.add holds18_33 (Block.ok.part holds18_34 0 1088 (by decide +kernel))))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_31 2529 1446) (Block.part data18_32 0 3837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 2529 1446 (by decide +kernel)) (Block.ok.part holds18_32 0 3837 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_30 1417 2558) (Block.part data18_31 0 2529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 1417 2558 (by decide +kernel)) (Block.ok.part holds18_31 0 2529 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_29 273 3702) (Block.part data18_30 0 1417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 273 3702 (by decide +kernel)) (Block.ok.part holds18_30 0 1417 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_27 3057 918) (Block.add data18_28 (Block.part data18_29 0 273)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3057 918 (by decide +kernel)) (Block.ok.add holds18_28 (Block.ok.part holds18_29 0 273 (by decide +kernel))))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_26 1846 2129) (Block.part data18_27 0 3057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 1846 2129 (by decide +kernel)) (Block.ok.part holds18_27 0 3057 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_25 762 3213) (Block.part data18_26 0 1846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 762 3213 (by decide +kernel)) (Block.ok.part holds18_26 0 1846 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_23 3584 391) (Block.add data18_24 (Block.part data18_25 0 762)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3584 391 (by decide +kernel)) (Block.ok.add holds18_24 (Block.ok.part holds18_25 0 762 (by decide +kernel))))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_22 2290 1685) (Block.part data18_23 0 3584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2290 1685 (by decide +kernel)) (Block.ok.part holds18_23 0 3584 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_21 1107 2867) (Block.part data18_22 0 2290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1107 2867 (by decide +kernel)) (Block.ok.part holds18_22 0 2290 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_19 3888 87) (Block.add data18_20 (Block.part data18_21 0 1107)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 3888 87 (by decide +kernel)) (Block.ok.add holds18_20 (Block.ok.part holds18_21 0 1107 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_18 3018 957) (Block.part data18_19 0 3888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3018 957 (by decide +kernel)) (Block.ok.part holds18_19 0 3888 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_17 1981 1994) (Block.part data18_18 0 3018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1981 1994 (by decide +kernel)) (Block.ok.part holds18_18 0 3018 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_16 954 3021) (Block.part data18_17 0 1981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 954 3021 (by decide +kernel)) (Block.ok.part holds18_17 0 1981 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_14 3965 9) (Block.add data18_15 (Block.part data18_16 0 954)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3965 9 (by decide +kernel)) (Block.ok.add holds18_15 (Block.ok.part holds18_16 0 954 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_13 3153 822) (Block.part data18_14 0 3965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3153 822 (by decide +kernel)) (Block.ok.part holds18_14 0 3965 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_12 2323 1652) (Block.part data18_13 0 3153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2323 1652 (by decide +kernel)) (Block.ok.part holds18_13 0 3153 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_11 1635 2340) (Block.part data18_12 0 2323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1635 2340 (by decide +kernel)) (Block.ok.part holds18_12 0 2323 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 1061 2914) (Block.part data18_11 0 1635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1061 2914 (by decide +kernel)) (Block.ok.part holds18_11 0 1635 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 674 3301) (Block.part data18_10 0 1061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 674 3301 (by decide +kernel)) (Block.ok.part holds18_10 0 1061 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 405 3570) (Block.part data18_9 0 674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 405 3570 (by decide +kernel)) (Block.ok.part holds18_9 0 674 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 3919 56) (Block.add data18_7 (Block.part data18_8 0 405)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3919 56 (by decide +kernel)) (Block.ok.add holds18_7 (Block.ok.part holds18_8 0 405 (by decide +kernel))))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 3446 529) (Block.part data18_6 0 3919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3446 529 (by decide +kernel)) (Block.ok.part holds18_6 0 3919 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 3032 943) (Block.part data18_5 0 3446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3032 943 (by decide +kernel)) (Block.ok.part holds18_5 0 3446 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2362 1613) (Block.part data18_4 0 3032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2362 1613 (by decide +kernel)) (Block.ok.part holds18_4 0 3032 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1616 2359) (Block.part data18_3 0 2362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1616 2359 (by decide +kernel)) (Block.ok.part holds18_3 0 2362 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 808 3167) (Block.part data18_2 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 808 3167 (by decide +kernel)) (Block.ok.part holds18_2 0 1616 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 808 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_32 2398 1574) data17_33)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 2398 1574 (by decide +kernel)) holds17_33)

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_31 779 3193) (Block.part data17_32 0 2398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 779 3193 (by decide +kernel)) (Block.ok.part holds17_32 0 2398 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_29 3199 773) (Block.add data17_30 (Block.part data17_31 0 779)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 3199 773 (by decide +kernel)) (Block.ok.add holds17_30 (Block.ok.part holds17_31 0 779 (by decide +kernel))))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_28 1503 2469) (Block.part data17_29 0 3199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 1503 2469 (by decide +kernel)) (Block.ok.part holds17_29 0 3199 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_26 3834 138) (Block.add data17_27 (Block.part data17_28 0 1503)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 3834 138 (by decide +kernel)) (Block.ok.add holds17_27 (Block.ok.part holds17_28 0 1503 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_25 2186 1786) (Block.part data17_26 0 3834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 2186 1786 (by decide +kernel)) (Block.ok.part holds17_26 0 3834 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_24 625 3348) (Block.part data17_25 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 625 3348 (by decide +kernel)) (Block.ok.part holds17_25 0 2186 (by decide +kernel)))
