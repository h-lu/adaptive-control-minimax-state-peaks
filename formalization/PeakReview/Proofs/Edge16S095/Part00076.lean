module

public import PeakReview.Proofs.Edge16S095.Part00069

/-! Terminal root 16. The kernel checks every transition on 167,023 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_32 2686 1313) (Block.part data17_33 0 3887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 2686 1313 (by decide +kernel)) (Block.ok.part holds17_33 0 3887 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_31 1491 2507) (Block.part data17_32 0 2686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 1491 2507 (by decide +kernel)) (Block.ok.part holds17_32 0 2686 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_30 627 3372) (Block.part data17_31 0 1491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 627 3372 (by decide +kernel)) (Block.ok.part holds17_31 0 1491 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_28 3652 347) (Block.add data17_29 (Block.part data17_30 0 627)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 3652 347 (by decide +kernel)) (Block.ok.add holds17_29 (Block.ok.part holds17_30 0 627 (by decide +kernel))))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_27 2525 1474) (Block.part data17_28 0 3652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 2525 1474 (by decide +kernel)) (Block.ok.part holds17_28 0 3652 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_26 1528 2470) (Block.part data17_27 0 2525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 1528 2470 (by decide +kernel)) (Block.ok.part holds17_27 0 2525 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_25 536 3463) (Block.part data17_26 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 536 3463 (by decide +kernel)) (Block.ok.part holds17_26 0 1528 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_23 3611 388) (Block.add data17_24 (Block.part data17_25 0 536)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3611 388 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 536 (by decide +kernel))))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_22 2763 1236) (Block.part data17_23 0 3611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 2763 1236 (by decide +kernel)) (Block.ok.part holds17_23 0 3611 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 1725 2273) (Block.part data17_22 0 2763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 1725 2273 (by decide +kernel)) (Block.ok.part holds17_22 0 2763 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 830 3169) (Block.part data17_21 0 1725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 830 3169 (by decide +kernel)) (Block.ok.part holds17_21 0 1725 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_18 3645 354) (Block.add data17_19 (Block.part data17_20 0 830)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 3645 354 (by decide +kernel)) (Block.ok.add holds17_19 (Block.ok.part holds17_20 0 830 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 2378 1621) (Block.part data17_18 0 3645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 2378 1621 (by decide +kernel)) (Block.ok.part holds17_18 0 3645 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 1160 2838) (Block.part data17_17 0 2378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1160 2838 (by decide +kernel)) (Block.ok.part holds17_17 0 2378 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 3900 98) (Block.add data17_15 (Block.part data17_16 0 1160)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 3900 98 (by decide +kernel)) (Block.ok.add holds17_15 (Block.ok.part holds17_16 0 1160 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 2711 1288) (Block.part data17_14 0 3900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 2711 1288 (by decide +kernel)) (Block.ok.part holds17_14 0 3900 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 1602 2396) (Block.part data17_13 0 2711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1602 2396 (by decide +kernel)) (Block.ok.part holds17_13 0 2711 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 479 3520) (Block.part data17_12 0 1602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 479 3520 (by decide +kernel)) (Block.ok.part holds17_12 0 1602 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 3312 686) (Block.add data17_10 (Block.part data17_11 0 479)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3312 686 (by decide +kernel)) (Block.ok.add holds17_10 (Block.ok.part holds17_11 0 479 (by decide +kernel))))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 2328 1671) (Block.part data17_9 0 3312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2328 1671 (by decide +kernel)) (Block.ok.part holds17_9 0 3312 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 1273 2725) (Block.part data17_8 0 2328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1273 2725 (by decide +kernel)) (Block.ok.part holds17_8 0 2328 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 258 3741) (Block.part data17_7 0 1273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 258 3741 (by decide +kernel)) (Block.ok.part holds17_7 0 1273 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 3326 672) (Block.add data17_5 (Block.part data17_6 0 258)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3326 672 (by decide +kernel)) (Block.ok.add holds17_5 (Block.ok.part holds17_6 0 258 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 2304 1695) (Block.part data17_4 0 3326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2304 1695 (by decide +kernel)) (Block.ok.part holds17_4 0 3326 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1407 2591) (Block.part data17_3 0 2304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1407 2591 (by decide +kernel)) (Block.ok.part holds17_3 0 2304 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 578 3421) (Block.part data17_2 0 1407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 578 3421 (by decide +kernel)) (Block.ok.part holds17_2 0 1407 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 578 (by decide +kernel)))

theorem holds15_25 : Block.ok 16 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_34 2257 1701) data16_35)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 2257 1701 (by decide +kernel)) holds16_35)

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_33 566 3392) (Block.part data16_34 0 2257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 566 3392 (by decide +kernel)) (Block.ok.part holds16_34 0 2257 (by decide +kernel)))

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_31 2817 1141) (Block.add data16_32 (Block.part data16_33 0 566)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 2817 1141 (by decide +kernel)) (Block.ok.add holds16_32 (Block.ok.part holds16_33 0 566 (by decide +kernel))))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_30 1211 2747) (Block.part data16_31 0 2817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 1211 2747 (by decide +kernel)) (Block.ok.part holds16_31 0 2817 (by decide +kernel)))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_28 3540 418) (Block.add data16_29 (Block.part data16_30 0 1211)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 3540 418 (by decide +kernel)) (Block.ok.add holds16_29 (Block.ok.part holds16_30 0 1211 (by decide +kernel))))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_27 1797 2161) (Block.part data16_28 0 3540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 1797 2161 (by decide +kernel)) (Block.ok.part holds16_28 0 3540 (by decide +kernel)))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_26 183 3776) (Block.part data16_27 0 1797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 183 3776 (by decide +kernel)) (Block.ok.part holds16_27 0 1797 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_24 2601 1357) (Block.add data16_25 (Block.part data16_26 0 183)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2601 1357 (by decide +kernel)) (Block.ok.add holds16_25 (Block.ok.part holds16_26 0 183 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_23 1121 2837) (Block.part data16_24 0 2601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 1121 2837 (by decide +kernel)) (Block.ok.part holds16_24 0 2601 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 3585 373) (Block.add data16_22 (Block.part data16_23 0 1121)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 3585 373 (by decide +kernel)) (Block.ok.add holds16_22 (Block.ok.part holds16_23 0 1121 (by decide +kernel))))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_20 2046 1912) (Block.part data16_21 0 3585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 2046 1912 (by decide +kernel)) (Block.ok.part holds16_21 0 3585 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_19 566 3393) (Block.part data16_20 0 2046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 566 3393 (by decide +kernel)) (Block.ok.part holds16_20 0 2046 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 3096 862) (Block.add data16_18 (Block.part data16_19 0 566)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 3096 862 (by decide +kernel)) (Block.ok.add holds16_18 (Block.ok.part holds16_19 0 566 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 1588 2371) (Block.part data16_17 0 3096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 1588 2371 (by decide +kernel)) (Block.ok.part holds16_17 0 3096 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 37 3921) (Block.part data16_16 0 1588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 37 3921 (by decide +kernel)) (Block.ok.part holds16_16 0 1588 (by decide +kernel)))
