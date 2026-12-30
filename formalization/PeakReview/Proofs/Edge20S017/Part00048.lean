module

public import PeakReview.Proofs.Edge20S017.Part00041

/-! Terminal root 20. The kernel checks every transition on 166,933 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_39 : Block.ok 20 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_41 1561 2428) (Block.part data18_42 0 1447))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 1561 2428 (by decide +kernel)) (Block.ok.part holds18_42 0 1447 (by decide +kernel)))

theorem holds17_38 : Block.ok 20 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_40 1688 2302) (Block.part data18_41 0 1561))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 1688 2302 (by decide +kernel)) (Block.ok.part holds18_41 0 1561 (by decide +kernel)))

theorem holds17_37 : Block.ok 20 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_39 1619 2370) (Block.part data18_40 0 1688))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 1619 2370 (by decide +kernel)) (Block.ok.part holds18_40 0 1688 (by decide +kernel)))

theorem holds17_36 : Block.ok 20 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_38 1357 2632) (Block.part data18_39 0 1619))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 1357 2632 (by decide +kernel)) (Block.ok.part holds18_39 0 1619 (by decide +kernel)))

theorem holds17_35 : Block.ok 20 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_37 1256 2734) (Block.part data18_38 0 1357))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 1256 2734 (by decide +kernel)) (Block.ok.part holds18_38 0 1357 (by decide +kernel)))

theorem holds17_34 : Block.ok 20 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_36 1033 2956) (Block.part data18_37 0 1256))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 1033 2956 (by decide +kernel)) (Block.ok.part holds18_37 0 1256 (by decide +kernel)))

theorem holds17_33 : Block.ok 20 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_35 827 3162) (Block.part data18_36 0 1033))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 827 3162 (by decide +kernel)) (Block.ok.part holds18_36 0 1033 (by decide +kernel)))

theorem holds17_32 : Block.ok 20 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_34 586 3404) (Block.part data18_35 0 827))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 586 3404 (by decide +kernel)) (Block.ok.part holds18_35 0 827 (by decide +kernel)))

theorem holds17_31 : Block.ok 20 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_33 469 3520) (Block.part data18_34 0 586))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 469 3520 (by decide +kernel)) (Block.ok.part holds18_34 0 586 (by decide +kernel)))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_32 428 3561) (Block.part data18_33 0 469))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 428 3561 (by decide +kernel)) (Block.ok.part holds18_33 0 469 (by decide +kernel)))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_31 218 3772) (Block.part data18_32 0 428))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 218 3772 (by decide +kernel)) (Block.ok.part holds18_32 0 428 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_29 3988 1) (Block.add data18_30 (Block.part data18_31 0 218)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 3988 1 (by decide +kernel)) (Block.ok.add holds18_30 (Block.ok.part holds18_31 0 218 (by decide +kernel))))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_28 3712 277) (Block.part data18_29 0 3988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 3712 277 (by decide +kernel)) (Block.ok.part holds18_29 0 3988 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_27 3318 672) (Block.part data18_28 0 3712))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3318 672 (by decide +kernel)) (Block.ok.part holds18_28 0 3712 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_26 2845 1144) (Block.part data18_27 0 3318))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2845 1144 (by decide +kernel)) (Block.ok.part holds18_27 0 3318 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_25 2495 1494) (Block.part data18_26 0 2845))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 2495 1494 (by decide +kernel)) (Block.ok.part holds18_26 0 2845 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_24 2201 1789) (Block.part data18_25 0 2495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 2201 1789 (by decide +kernel)) (Block.ok.part holds18_25 0 2495 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_23 1992 1997) (Block.part data18_24 0 2201))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1992 1997 (by decide +kernel)) (Block.ok.part holds18_24 0 2201 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_22 1797 2192) (Block.part data18_23 0 1992))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1797 2192 (by decide +kernel)) (Block.ok.part holds18_23 0 1992 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_21 1700 2290) (Block.part data18_22 0 1797))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1700 2290 (by decide +kernel)) (Block.ok.part holds18_22 0 1797 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_20 1295 2694) (Block.part data18_21 0 1700))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1295 2694 (by decide +kernel)) (Block.ok.part holds18_21 0 1700 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_19 851 3138) (Block.part data18_20 0 1295))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 851 3138 (by decide +kernel)) (Block.ok.part holds18_20 0 1295 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_18 409 3581) (Block.part data18_19 0 851))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 409 3581 (by decide +kernel)) (Block.ok.part holds18_19 0 851 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_17 91 3898) (Block.part data18_18 0 409))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 91 3898 (by decide +kernel)) (Block.ok.part holds18_18 0 409 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_15 3770 220) (Block.add data18_16 (Block.part data18_17 0 91)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3770 220 (by decide +kernel)) (Block.ok.add holds18_16 (Block.ok.part holds18_17 0 91 (by decide +kernel))))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_14 3482 507) (Block.part data18_15 0 3770))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3482 507 (by decide +kernel)) (Block.ok.part holds18_15 0 3770 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_13 3278 711) (Block.part data18_14 0 3482))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3278 711 (by decide +kernel)) (Block.ok.part holds18_14 0 3482 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_12 3067 923) (Block.part data18_13 0 3278))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3067 923 (by decide +kernel)) (Block.ok.part holds18_13 0 3278 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 2846 1143) (Block.part data18_12 0 3067))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2846 1143 (by decide +kernel)) (Block.ok.part holds18_12 0 3067 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 2573 1416) (Block.part data18_11 0 2846))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2573 1416 (by decide +kernel)) (Block.ok.part holds18_11 0 2846 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 2357 1633) (Block.part data18_10 0 2573))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2357 1633 (by decide +kernel)) (Block.ok.part holds18_10 0 2573 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 2091 1898) (Block.part data18_9 0 2357))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2091 1898 (by decide +kernel)) (Block.ok.part holds18_9 0 2357 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 2051 1938) (Block.part data18_8 0 2091))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2051 1938 (by decide +kernel)) (Block.ok.part holds18_8 0 2091 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 1657 2333) (Block.part data18_7 0 2051))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1657 2333 (by decide +kernel)) (Block.ok.part holds18_7 0 2051 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 1341 2648) (Block.part data18_6 0 1657))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1341 2648 (by decide +kernel)) (Block.ok.part holds18_6 0 1657 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 1052 2937) (Block.part data18_5 0 1341))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1052 2937 (by decide +kernel)) (Block.ok.part holds18_5 0 1341 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 592 3398) (Block.part data18_4 0 1052))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 592 3398 (by decide +kernel)) (Block.ok.part holds18_4 0 1052 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 284 3705) (Block.part data18_3 0 592))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 284 3705 (by decide +kernel)) (Block.ok.part holds18_3 0 592 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 52 3937) (Block.part data18_2 0 284))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 52 3937 (by decide +kernel)) (Block.ok.part holds18_2 0 284 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 52))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 52 (by decide +kernel)))

theorem holds16_50 : Block.ok 20 data16_50 :=
  Block.pass (b := (Block.part data17_57 105 3868)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_57 105 3868 (by decide +kernel))

theorem holds16_49 : Block.ok 20 data16_49 :=
  Block.pass (b := (Block.add (Block.part data17_56 192 3780) (Block.part data17_57 0 105))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_56 192 3780 (by decide +kernel)) (Block.ok.part holds17_57 0 105 (by decide +kernel)))
