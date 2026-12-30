module

public import PeakReview.Proofs.Edge16S086.Part00062

/-! Terminal root 16. The kernel checks every transition on 166,051 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_40 1329 2701) (Block.part data17_41 0 3029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 1329 2701 (by decide +kernel)) (Block.ok.part holds17_41 0 3029 (by decide +kernel)))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_38 3854 175) (Block.add data17_39 (Block.part data17_40 0 1329)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 3854 175 (by decide +kernel)) (Block.ok.add holds17_39 (Block.ok.part holds17_40 0 1329 (by decide +kernel))))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_37 2412 1617) (Block.part data17_38 0 3854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 2412 1617 (by decide +kernel)) (Block.ok.part holds17_38 0 3854 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_36 940 3089) (Block.part data17_37 0 2412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 940 3089 (by decide +kernel)) (Block.ok.part holds17_37 0 2412 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_34 3554 475) (Block.add data17_35 (Block.part data17_36 0 940)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 3554 475 (by decide +kernel)) (Block.ok.add holds17_35 (Block.ok.part holds17_36 0 940 (by decide +kernel))))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_33 2037 1993) (Block.part data17_34 0 3554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 2037 1993 (by decide +kernel)) (Block.ok.part holds17_34 0 3554 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_32 556 3473) (Block.part data17_33 0 2037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 556 3473 (by decide +kernel)) (Block.ok.part holds17_33 0 2037 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_30 3106 923) (Block.add data17_31 (Block.part data17_32 0 556)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3106 923 (by decide +kernel)) (Block.ok.add holds17_31 (Block.ok.part holds17_32 0 556 (by decide +kernel))))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_29 1621 2408) (Block.part data17_30 0 3106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 1621 2408 (by decide +kernel)) (Block.ok.part holds17_30 0 3106 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 204 3825) (Block.part data17_29 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 204 3825 (by decide +kernel)) (Block.ok.part holds17_29 0 1621 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_26 2786 1244) (Block.add data17_27 (Block.part data17_28 0 204)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 2786 1244 (by decide +kernel)) (Block.ok.add holds17_27 (Block.ok.part holds17_28 0 204 (by decide +kernel))))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_25 1327 2702) (Block.part data17_26 0 2786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 1327 2702 (by decide +kernel)) (Block.ok.part holds17_26 0 2786 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_23 3964 65) (Block.add data17_24 (Block.part data17_25 0 1327)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3964 65 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 1327 (by decide +kernel))))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_22 2676 1353) (Block.part data17_23 0 3964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 2676 1353 (by decide +kernel)) (Block.ok.part holds17_23 0 3964 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 1498 2531) (Block.part data17_22 0 2676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 1498 2531 (by decide +kernel)) (Block.ok.part holds17_22 0 2676 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 265 3765) (Block.part data17_21 0 1498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 265 3765 (by decide +kernel)) (Block.ok.part holds17_21 0 1498 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_18 3182 847) (Block.add data17_19 (Block.part data17_20 0 265)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 3182 847 (by decide +kernel)) (Block.ok.add holds17_19 (Block.ok.part holds17_20 0 265 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 2054 1975) (Block.part data17_18 0 3182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 2054 1975 (by decide +kernel)) (Block.ok.part holds17_18 0 3182 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 940 3089) (Block.part data17_17 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 940 3089 (by decide +kernel)) (Block.ok.part holds17_17 0 2054 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 3916 113) (Block.add data17_15 (Block.part data17_16 0 940)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 3916 113 (by decide +kernel)) (Block.ok.add holds17_15 (Block.ok.part holds17_16 0 940 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 2722 1308) (Block.part data17_14 0 3916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 2722 1308 (by decide +kernel)) (Block.ok.part holds17_14 0 3916 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 1712 2317) (Block.part data17_13 0 2722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1712 2317 (by decide +kernel)) (Block.ok.part holds17_13 0 2722 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 695 3334) (Block.part data17_12 0 1712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 695 3334 (by decide +kernel)) (Block.ok.part holds17_12 0 1712 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 3588 441) (Block.add data17_10 (Block.part data17_11 0 695)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3588 441 (by decide +kernel)) (Block.ok.add holds17_10 (Block.ok.part holds17_11 0 695 (by decide +kernel))))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 2669 1360) (Block.part data17_9 0 3588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2669 1360 (by decide +kernel)) (Block.ok.part holds17_9 0 3588 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 1558 2471) (Block.part data17_8 0 2669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1558 2471 (by decide +kernel)) (Block.ok.part holds17_8 0 2669 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 643 3387) (Block.part data17_7 0 1558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 643 3387 (by decide +kernel)) (Block.ok.part holds17_7 0 1558 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 3882 147) (Block.add data17_5 (Block.part data17_6 0 643)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3882 147 (by decide +kernel)) (Block.ok.add holds17_5 (Block.ok.part holds17_6 0 643 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 2940 1089) (Block.part data17_4 0 3882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2940 1089 (by decide +kernel)) (Block.ok.part holds17_4 0 3882 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2077 1952) (Block.part data17_3 0 2940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2077 1952 (by decide +kernel)) (Block.ok.part holds17_3 0 2940 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1128 2901) (Block.part data17_2 0 2077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1128 2901 (by decide +kernel)) (Block.ok.part holds17_2 0 2077 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1128 (by decide +kernel)))

theorem holds15_28 : Block.ok 16 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_39 2228 1736) data16_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_39 2228 1736 (by decide +kernel)) holds16_40)

theorem holds15_27 : Block.ok 16 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_38 402 3561) (Block.part data16_39 0 2228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 402 3561 (by decide +kernel)) (Block.ok.part holds16_39 0 2228 (by decide +kernel)))

theorem holds15_26 : Block.ok 16 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_36 2598 1365) (Block.add data16_37 (Block.part data16_38 0 402)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 2598 1365 (by decide +kernel)) (Block.ok.add holds16_37 (Block.ok.part holds16_38 0 402 (by decide +kernel))))

theorem holds15_25 : Block.ok 16 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_35 890 3074) (Block.part data16_36 0 2598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 890 3074 (by decide +kernel)) (Block.ok.part holds16_36 0 2598 (by decide +kernel)))

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_33 3003 961) (Block.add data16_34 (Block.part data16_35 0 890)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 3003 961 (by decide +kernel)) (Block.ok.add holds16_34 (Block.ok.part holds16_35 0 890 (by decide +kernel))))

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_32 1293 2670) (Block.part data16_33 0 3003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 1293 2670 (by decide +kernel)) (Block.ok.part holds16_33 0 3003 (by decide +kernel)))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_30 3489 474) (Block.add data16_31 (Block.part data16_32 0 1293)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 3489 474 (by decide +kernel)) (Block.ok.add holds16_31 (Block.ok.part holds16_32 0 1293 (by decide +kernel))))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_29 1829 2135) (Block.part data16_30 0 3489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 1829 2135 (by decide +kernel)) (Block.ok.part holds16_30 0 3489 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_28 118 3845) (Block.part data16_29 0 1829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 118 3845 (by decide +kernel)) (Block.ok.part holds16_29 0 1829 (by decide +kernel)))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_26 2330 1634) (Block.add data16_27 (Block.part data16_28 0 118)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 2330 1634 (by decide +kernel)) (Block.ok.add holds16_27 (Block.ok.part holds16_28 0 118 (by decide +kernel))))
