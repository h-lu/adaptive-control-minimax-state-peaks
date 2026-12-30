module

public import PeakReview.Proofs.Edge16S098.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,822 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S098
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.part data26_7 519 3187)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_7 519 3187 (by decide +kernel))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_6 1432 2544) (Block.part data26_7 0 519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 1432 2544 (by decide +kernel)) (Block.ok.part holds26_7 0 519 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_5 2509 1466) (Block.part data26_6 0 1432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 2509 1466 (by decide +kernel)) (Block.ok.part holds26_6 0 1432 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_4 3714 262) (Block.part data26_5 0 2509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 3714 262 (by decide +kernel)) (Block.ok.part holds26_5 0 2509 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.part data26_4 537 3177)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_4 537 3177 (by decide +kernel))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_3 1253 2723) (Block.part data26_4 0 537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 1253 2723 (by decide +kernel)) (Block.ok.part holds26_4 0 537 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_2 2304 1672) (Block.part data26_3 0 1253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2304 1672 (by decide +kernel)) (Block.ok.part holds26_3 0 1253 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_1 3597 379) (Block.part data26_2 0 2304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 3597 379 (by decide +kernel)) (Block.ok.part holds26_2 0 2304 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.part data26_1 1063 2534)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 1063 2534 (by decide +kernel))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2266 1709) (Block.part data26_1 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2266 1709 (by decide +kernel)) (Block.ok.part holds26_1 0 1063 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2266)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2266 (by decide +kernel))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part data25_28 3882 125) data25_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 3882 125 (by decide +kernel)) holds25_29)

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part data25_27 3824 182) (Block.part data25_28 0 3882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 3824 182 (by decide +kernel)) (Block.ok.part holds25_28 0 3882 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part data25_26 3828 179) (Block.part data25_27 0 3824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 3828 179 (by decide +kernel)) (Block.ok.part holds25_27 0 3824 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.part data25_26 64 3764)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_26 64 3764 (by decide +kernel))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_25 330 3677) (Block.part data25_26 0 64))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 330 3677 (by decide +kernel)) (Block.ok.part holds25_26 0 64 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_24 620 3386) (Block.part data25_25 0 330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 620 3386 (by decide +kernel)) (Block.ok.part holds25_25 0 330 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_23 806 3201) (Block.part data25_24 0 620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 806 3201 (by decide +kernel)) (Block.ok.part holds25_24 0 620 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_22 967 3040) (Block.part data25_23 0 806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 967 3040 (by decide +kernel)) (Block.ok.part holds25_23 0 806 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_21 1324 2682) (Block.part data25_22 0 967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 1324 2682 (by decide +kernel)) (Block.ok.part holds25_22 0 967 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_20 1713 2294) (Block.part data25_21 0 1324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 1713 2294 (by decide +kernel)) (Block.ok.part holds25_21 0 1324 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_19 2041 1965) (Block.part data25_20 0 1713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 2041 1965 (by decide +kernel)) (Block.ok.part holds25_20 0 1713 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_18 2344 1663) (Block.part data25_19 0 2041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 2344 1663 (by decide +kernel)) (Block.ok.part holds25_19 0 2041 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_17 2847 1160) (Block.part data25_18 0 2344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 2847 1160 (by decide +kernel)) (Block.ok.part holds25_18 0 2344 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_16 3431 575) (Block.part data25_17 0 2847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 3431 575 (by decide +kernel)) (Block.ok.part holds25_17 0 2847 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_15 3776 231) (Block.part data25_16 0 3431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 3776 231 (by decide +kernel)) (Block.ok.part holds25_16 0 3431 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.part data25_15 123 3653)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_15 123 3653 (by decide +kernel))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_14 757 3250) (Block.part data25_15 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 757 3250 (by decide +kernel)) (Block.ok.part holds25_15 0 123 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_13 1526 2480) (Block.part data25_14 0 757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 1526 2480 (by decide +kernel)) (Block.ok.part holds25_14 0 757 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_12 2277 1730) (Block.part data25_13 0 1526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 2277 1730 (by decide +kernel)) (Block.ok.part holds25_13 0 1526 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_11 3034 973) (Block.part data25_12 0 2277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 3034 973 (by decide +kernel)) (Block.ok.part holds25_12 0 2277 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_10 3630 376) (Block.part data25_11 0 3034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 3630 376 (by decide +kernel)) (Block.ok.part holds25_11 0 3034 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_9 3952 55) (Block.part data25_10 0 3630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 3952 55 (by decide +kernel)) (Block.ok.part holds25_10 0 3630 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.part data25_9 202 3750)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_9 202 3750 (by decide +kernel))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_8 614 3392) (Block.part data25_9 0 202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 614 3392 (by decide +kernel)) (Block.ok.part holds25_9 0 202 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_7 1402 2605) (Block.part data25_8 0 614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 1402 2605 (by decide +kernel)) (Block.ok.part holds25_8 0 614 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_6 2364 1643) (Block.part data25_7 0 1402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 2364 1643 (by decide +kernel)) (Block.ok.part holds25_7 0 1402 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_5 2684 1322) (Block.part data25_6 0 2364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 2684 1322 (by decide +kernel)) (Block.ok.part holds25_6 0 2364 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_4 3050 957) (Block.part data25_5 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 3050 957 (by decide +kernel)) (Block.ok.part holds25_5 0 2684 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_3 3639 368) (Block.part data25_4 0 3050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 3639 368 (by decide +kernel)) (Block.ok.part holds25_4 0 3050 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.part data25_3 419 3220)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 419 3220 (by decide +kernel))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 1192 2814) (Block.part data25_3 0 419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 1192 2814 (by decide +kernel)) (Block.ok.part holds25_3 0 419 (by decide +kernel)))
