module

public import PeakReview.Proofs.Edge16S101S007.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,787 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_22 2695 1231) (Block.part data8_23 0 2934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 2695 1231 (by decide +kernel)) (Block.ok.part holds8_23 0 2934 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_21 2543 1383) (Block.part data8_22 0 2695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 2543 1383 (by decide +kernel)) (Block.ok.part holds8_22 0 2695 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_20 2478 1448) (Block.part data8_21 0 2543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 2478 1448 (by decide +kernel)) (Block.ok.part holds8_21 0 2543 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_19 2143 1783) (Block.part data8_20 0 2478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 2143 1783 (by decide +kernel)) (Block.ok.part holds8_20 0 2478 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_18 1882 2044) (Block.part data8_19 0 2143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 1882 2044 (by decide +kernel)) (Block.ok.part holds8_19 0 2143 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_17 1512 2413) (Block.part data8_18 0 1882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 1512 2413 (by decide +kernel)) (Block.ok.part holds8_18 0 1882 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_16 1125 2801) (Block.part data8_17 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 1125 2801 (by decide +kernel)) (Block.ok.part holds8_17 0 1512 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_15 720 3206) (Block.part data8_16 0 1125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 720 3206 (by decide +kernel)) (Block.ok.part holds8_16 0 1125 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_14 402 3524) (Block.part data8_15 0 720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 402 3524 (by decide +kernel)) (Block.ok.part holds8_15 0 720 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_13 166 3760) (Block.part data8_14 0 402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 166 3760 (by decide +kernel)) (Block.ok.part holds8_14 0 402 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_12 3 3923) (Block.part data8_13 0 166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3 3923 (by decide +kernel)) (Block.ok.part holds8_13 0 166 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_10 3790 136) (Block.add data8_11 (Block.part data8_12 0 3)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 3790 136 (by decide +kernel)) (Block.ok.add holds8_11 (Block.ok.part holds8_12 0 3 (by decide +kernel))))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_9 3597 329) (Block.part data8_10 0 3790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 3597 329 (by decide +kernel)) (Block.ok.part holds8_10 0 3790 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_8 3486 440) (Block.part data8_9 0 3597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 3486 440 (by decide +kernel)) (Block.ok.part holds8_9 0 3597 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 3429 497) (Block.part data8_8 0 3486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3429 497 (by decide +kernel)) (Block.ok.part holds8_8 0 3486 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 3491 435) (Block.part data8_7 0 3429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3491 435 (by decide +kernel)) (Block.ok.part holds8_7 0 3429 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 3419 507) (Block.part data8_6 0 3491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 3419 507 (by decide +kernel)) (Block.ok.part holds8_6 0 3491 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 3368 558) (Block.part data8_5 0 3419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 3368 558 (by decide +kernel)) (Block.ok.part holds8_5 0 3419 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 3335 591) (Block.part data8_4 0 3368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3335 591 (by decide +kernel)) (Block.ok.part holds8_4 0 3368 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 3272 654) (Block.part data8_3 0 3335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3272 654 (by decide +kernel)) (Block.ok.part holds8_3 0 3335 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 3338 588) (Block.part data8_2 0 3272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3338 588 (by decide +kernel)) (Block.ok.part holds8_2 0 3272 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3572 353) (Block.part data8_1 0 3338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3572 353 (by decide +kernel)) (Block.ok.part holds8_1 0 3338 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3572)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3572 (by decide +kernel))

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_32 3705 311) data7_33)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_32 3705 311 (by decide +kernel)) holds7_33)

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_31 3226 789) (Block.part data7_32 0 3705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 3226 789 (by decide +kernel)) (Block.ok.part holds7_32 0 3705 (by decide +kernel)))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_30 2845 1171) (Block.part data7_31 0 3226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_30 2845 1171 (by decide +kernel)) (Block.ok.part holds7_31 0 3226 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_29 2825 1190) (Block.part data7_30 0 2845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_29 2825 1190 (by decide +kernel)) (Block.ok.part holds7_30 0 2845 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_28 2637 1379) (Block.part data7_29 0 2825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 2637 1379 (by decide +kernel)) (Block.ok.part holds7_29 0 2825 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_27 2526 1489) (Block.part data7_28 0 2637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 2526 1489 (by decide +kernel)) (Block.ok.part holds7_28 0 2637 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_26 2097 1919) (Block.part data7_27 0 2526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 2097 1919 (by decide +kernel)) (Block.ok.part holds7_27 0 2526 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_25 1792 2224) (Block.part data7_26 0 2097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 1792 2224 (by decide +kernel)) (Block.ok.part holds7_26 0 2097 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_24 1459 2556) (Block.part data7_25 0 1792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 1459 2556 (by decide +kernel)) (Block.ok.part holds7_25 0 1792 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_23 1198 2818) (Block.part data7_24 0 1459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 1198 2818 (by decide +kernel)) (Block.ok.part holds7_24 0 1459 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_22 802 3213) (Block.part data7_23 0 1198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 802 3213 (by decide +kernel)) (Block.ok.part holds7_23 0 1198 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_21 483 3533) (Block.part data7_22 0 802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 483 3533 (by decide +kernel)) (Block.ok.part holds7_22 0 802 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_20 326 3689) (Block.part data7_21 0 483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 326 3689 (by decide +kernel)) (Block.ok.part holds7_21 0 483 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_19 155 3861) (Block.part data7_20 0 326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 155 3861 (by decide +kernel)) (Block.ok.part holds7_20 0 326 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_17 3819 197) (Block.add data7_18 (Block.part data7_19 0 155)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 3819 197 (by decide +kernel)) (Block.ok.add holds7_18 (Block.ok.part holds7_19 0 155 (by decide +kernel))))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_16 3445 571) (Block.part data7_17 0 3819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 3445 571 (by decide +kernel)) (Block.ok.part holds7_17 0 3819 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_15 2966 1049) (Block.part data7_16 0 3445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2966 1049 (by decide +kernel)) (Block.ok.part holds7_16 0 3445 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_14 2454 1562) (Block.part data7_15 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2454 1562 (by decide +kernel)) (Block.ok.part holds7_15 0 2966 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_13 2014 2001) (Block.part data7_14 0 2454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2014 2001 (by decide +kernel)) (Block.ok.part holds7_14 0 2454 (by decide +kernel)))
