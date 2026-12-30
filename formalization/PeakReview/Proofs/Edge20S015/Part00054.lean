module

public import PeakReview.Proofs.Edge20S015.Part00047

/-! Terminal root 20. The kernel checks every transition on 167,914 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_41 : Block.ok 20 data15_41 :=
  Block.pass (b := (Block.add (Block.part data16_47 2144 1822) (Block.part data16_48 0 2565))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_47 2144 1822 (by decide +kernel)) (Block.ok.part holds16_48 0 2565 (by decide +kernel)))

theorem holds15_40 : Block.ok 20 data15_40 :=
  Block.pass (b := (Block.add (Block.part data16_46 1542 2424) (Block.part data16_47 0 2144))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_46 1542 2424 (by decide +kernel)) (Block.ok.part holds16_47 0 2144 (by decide +kernel)))

theorem holds15_39 : Block.ok 20 data15_39 :=
  Block.pass (b := (Block.add (Block.part data16_45 831 3135) (Block.part data16_46 0 1542))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_45 831 3135 (by decide +kernel)) (Block.ok.part holds16_46 0 1542 (by decide +kernel)))

theorem holds15_38 : Block.ok 20 data15_38 :=
  Block.pass (b := (Block.add (Block.part data16_43 3901 65) (Block.add data16_44 (Block.part data16_45 0 831)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_43 3901 65 (by decide +kernel)) (Block.ok.add holds16_44 (Block.ok.part holds16_45 0 831 (by decide +kernel))))

theorem holds15_37 : Block.ok 20 data15_37 :=
  Block.pass (b := (Block.add (Block.part data16_42 3078 888) (Block.part data16_43 0 3901))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_42 3078 888 (by decide +kernel)) (Block.ok.part holds16_43 0 3901 (by decide +kernel)))

theorem holds15_36 : Block.ok 20 data15_36 :=
  Block.pass (b := (Block.add (Block.part data16_41 2188 1778) (Block.part data16_42 0 3078))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_41 2188 1778 (by decide +kernel)) (Block.ok.part holds16_42 0 3078 (by decide +kernel)))

theorem holds15_35 : Block.ok 20 data15_35 :=
  Block.pass (b := (Block.add (Block.part data16_40 1476 2490) (Block.part data16_41 0 2188))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_40 1476 2490 (by decide +kernel)) (Block.ok.part holds16_41 0 2188 (by decide +kernel)))

theorem holds15_34 : Block.ok 20 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_39 713 3253) (Block.part data16_40 0 1476))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_39 713 3253 (by decide +kernel)) (Block.ok.part holds16_40 0 1476 (by decide +kernel)))

theorem holds15_33 : Block.ok 20 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_37 3938 28) (Block.add data16_38 (Block.part data16_39 0 713)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 3938 28 (by decide +kernel)) (Block.ok.add holds16_38 (Block.ok.part holds16_39 0 713 (by decide +kernel))))

theorem holds15_32 : Block.ok 20 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_36 3280 686) (Block.part data16_37 0 3938))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 3280 686 (by decide +kernel)) (Block.ok.part holds16_37 0 3938 (by decide +kernel)))

theorem holds15_31 : Block.ok 20 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_35 2600 1366) (Block.part data16_36 0 3280))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 2600 1366 (by decide +kernel)) (Block.ok.part holds16_36 0 3280 (by decide +kernel)))

theorem holds15_30 : Block.ok 20 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_34 2022 1944) (Block.part data16_35 0 2600))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 2022 1944 (by decide +kernel)) (Block.ok.part holds16_35 0 2600 (by decide +kernel)))

theorem holds15_29 : Block.ok 20 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_33 1479 2487) (Block.part data16_34 0 2022))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 1479 2487 (by decide +kernel)) (Block.ok.part holds16_34 0 2022 (by decide +kernel)))

theorem holds15_28 : Block.ok 20 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_32 950 3016) (Block.part data16_33 0 1479))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 950 3016 (by decide +kernel)) (Block.ok.part holds16_33 0 1479 (by decide +kernel)))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_31 335 3631) (Block.part data16_32 0 950))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 335 3631 (by decide +kernel)) (Block.ok.part holds16_32 0 950 (by decide +kernel)))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_29 3547 419) (Block.add data16_30 (Block.part data16_31 0 335)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 3547 419 (by decide +kernel)) (Block.ok.add holds16_30 (Block.ok.part holds16_31 0 335 (by decide +kernel))))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_28 2955 1011) (Block.part data16_29 0 3547))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 2955 1011 (by decide +kernel)) (Block.ok.part holds16_29 0 3547 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_27 2282 1684) (Block.part data16_28 0 2955))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 2282 1684 (by decide +kernel)) (Block.ok.part holds16_28 0 2955 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_26 1650 2316) (Block.part data16_27 0 2282))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 1650 2316 (by decide +kernel)) (Block.ok.part holds16_27 0 2282 (by decide +kernel)))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_25 948 3018) (Block.part data16_26 0 1650))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 948 3018 (by decide +kernel)) (Block.ok.part holds16_26 0 1650 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_24 232 3734) (Block.part data16_25 0 948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 232 3734 (by decide +kernel)) (Block.ok.part holds16_25 0 948 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_22 3431 535) (Block.add data16_23 (Block.part data16_24 0 232)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 3431 535 (by decide +kernel)) (Block.ok.add holds16_23 (Block.ok.part holds16_24 0 232 (by decide +kernel))))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_21 2813 1153) (Block.part data16_22 0 3431))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 2813 1153 (by decide +kernel)) (Block.ok.part holds16_22 0 3431 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_20 2172 1794) (Block.part data16_21 0 2813))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 2172 1794 (by decide +kernel)) (Block.ok.part holds16_21 0 2813 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_19 1463 2503) (Block.part data16_20 0 2172))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 1463 2503 (by decide +kernel)) (Block.ok.part holds16_20 0 2172 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_18 744 3222) (Block.part data16_19 0 1463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 744 3222 (by decide +kernel)) (Block.ok.part holds16_19 0 1463 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_16 3855 111) (Block.add data16_17 (Block.part data16_18 0 744)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 3855 111 (by decide +kernel)) (Block.ok.add holds16_17 (Block.ok.part holds16_18 0 744 (by decide +kernel))))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_15 3218 748) (Block.part data16_16 0 3855))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3218 748 (by decide +kernel)) (Block.ok.part holds16_16 0 3855 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_14 2389 1577) (Block.part data16_15 0 3218))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2389 1577 (by decide +kernel)) (Block.ok.part holds16_15 0 3218 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_13 1777 2189) (Block.part data16_14 0 2389))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 1777 2189 (by decide +kernel)) (Block.ok.part holds16_14 0 2389 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_12 1014 2952) (Block.part data16_13 0 1777))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1014 2952 (by decide +kernel)) (Block.ok.part holds16_13 0 1777 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_11 419 3547) (Block.part data16_12 0 1014))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 419 3547 (by decide +kernel)) (Block.ok.part holds16_12 0 1014 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_9 3711 255) (Block.add data16_10 (Block.part data16_11 0 419)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 3711 255 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 419 (by decide +kernel))))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_8 3060 906) (Block.part data16_9 0 3711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3060 906 (by decide +kernel)) (Block.ok.part holds16_9 0 3711 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 2538 1428) (Block.part data16_8 0 3060))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 2538 1428 (by decide +kernel)) (Block.ok.part holds16_8 0 3060 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 2124 1842) (Block.part data16_7 0 2538))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2124 1842 (by decide +kernel)) (Block.ok.part holds16_7 0 2538 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 1750 2216) (Block.part data16_6 0 2124))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1750 2216 (by decide +kernel)) (Block.ok.part holds16_6 0 2124 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1391 2575) (Block.part data16_5 0 1750))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1391 2575 (by decide +kernel)) (Block.ok.part holds16_5 0 1750 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1111 2855) (Block.part data16_4 0 1391))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1111 2855 (by decide +kernel)) (Block.ok.part holds16_4 0 1391 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 840 3126) (Block.part data16_3 0 1111))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 840 3126 (by decide +kernel)) (Block.ok.part holds16_3 0 1111 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 570 3396) (Block.part data16_2 0 840))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 570 3396 (by decide +kernel)) (Block.ok.part holds16_2 0 840 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 570))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 570 (by decide +kernel)))
