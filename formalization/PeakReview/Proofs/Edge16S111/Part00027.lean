module

public import PeakReview.Proofs.Edge16S111.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,395 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S111
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_19 3350 664) (Block.add data25_20 (Block.part data25_21 0 187)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 3350 664 (by decide +kernel)) (Block.ok.add holds25_20 (Block.ok.part holds25_21 0 187 (by decide +kernel))))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_18 2550 1464) (Block.part data25_19 0 3350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 2550 1464 (by decide +kernel)) (Block.ok.part holds25_19 0 3350 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_17 1652 2362) (Block.part data25_18 0 2550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 1652 2362 (by decide +kernel)) (Block.ok.part holds25_18 0 2550 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_16 848 3166) (Block.part data25_17 0 1652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 848 3166 (by decide +kernel)) (Block.ok.part holds25_17 0 1652 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_15 56 3958) (Block.part data25_16 0 848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 56 3958 (by decide +kernel)) (Block.ok.part holds25_16 0 848 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_13 2906 1108) (Block.add data25_14 (Block.part data25_15 0 56)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 2906 1108 (by decide +kernel)) (Block.ok.add holds25_14 (Block.ok.part holds25_15 0 56 (by decide +kernel))))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_12 1721 2293) (Block.part data25_13 0 2906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 1721 2293 (by decide +kernel)) (Block.ok.part holds25_13 0 2906 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_11 967 3047) (Block.part data25_12 0 1721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 967 3047 (by decide +kernel)) (Block.ok.part holds25_12 0 1721 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_10 372 3642) (Block.part data25_11 0 967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 372 3642 (by decide +kernel)) (Block.ok.part holds25_11 0 967 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_8 3706 308) (Block.add data25_9 (Block.part data25_10 0 372)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 3706 308 (by decide +kernel)) (Block.ok.add holds25_9 (Block.ok.part holds25_10 0 372 (by decide +kernel))))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_7 3020 994) (Block.part data25_8 0 3706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 3020 994 (by decide +kernel)) (Block.ok.part holds25_8 0 3706 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_6 2399 1615) (Block.part data25_7 0 3020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 2399 1615 (by decide +kernel)) (Block.ok.part holds25_7 0 3020 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 1740 2274) (Block.part data25_6 0 2399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1740 2274 (by decide +kernel)) (Block.ok.part holds25_6 0 2399 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_4 1194 2820) (Block.part data25_5 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1194 2820 (by decide +kernel)) (Block.ok.part holds25_5 0 1740 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 677 3337) (Block.part data25_4 0 1194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 677 3337 (by decide +kernel)) (Block.ok.part holds25_4 0 1194 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 454 3560) (Block.part data25_3 0 677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 454 3560 (by decide +kernel)) (Block.ok.part holds25_3 0 677 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 232 3782) (Block.part data25_2 0 454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 232 3782 (by decide +kernel)) (Block.ok.part holds25_2 0 454 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 232 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.part data24_30 1186 2801)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_30 1186 2801 (by decide +kernel))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_29 2021 1965) (Block.part data24_30 0 1186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 2021 1965 (by decide +kernel)) (Block.ok.part holds24_30 0 1186 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_28 2713 1273) (Block.part data24_29 0 2021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 2713 1273 (by decide +kernel)) (Block.ok.part holds24_29 0 2021 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_27 3141 846) (Block.part data24_28 0 2713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 3141 846 (by decide +kernel)) (Block.ok.part holds24_28 0 2713 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_26 3321 665) (Block.part data24_27 0 3141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 3321 665 (by decide +kernel)) (Block.ok.part holds24_27 0 3141 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_25 3741 245) (Block.part data24_26 0 3321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 3741 245 (by decide +kernel)) (Block.ok.part holds24_26 0 3321 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.part data24_25 342 3399)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_25 342 3399 (by decide +kernel))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_24 558 3429) (Block.part data24_25 0 342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 558 3429 (by decide +kernel)) (Block.ok.part holds24_25 0 342 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_23 469 3517) (Block.part data24_24 0 558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 469 3517 (by decide +kernel)) (Block.ok.part holds24_24 0 558 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_22 308 3678) (Block.part data24_23 0 469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 308 3678 (by decide +kernel)) (Block.ok.part holds24_23 0 469 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_21 162 3824) (Block.part data24_22 0 308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 162 3824 (by decide +kernel)) (Block.ok.part holds24_22 0 308 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_19 3979 7) (Block.add data24_20 (Block.part data24_21 0 162)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 3979 7 (by decide +kernel)) (Block.ok.add holds24_20 (Block.ok.part holds24_21 0 162 (by decide +kernel))))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_18 3629 357) (Block.part data24_19 0 3979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 3629 357 (by decide +kernel)) (Block.ok.part holds24_19 0 3979 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_17 3570 417) (Block.part data24_18 0 3629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 3570 417 (by decide +kernel)) (Block.ok.part holds24_18 0 3629 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_16 3489 497) (Block.part data24_17 0 3570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 3489 497 (by decide +kernel)) (Block.ok.part holds24_17 0 3570 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_15 3490 496) (Block.part data24_16 0 3489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 3490 496 (by decide +kernel)) (Block.ok.part holds24_16 0 3489 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_14 3594 392) (Block.part data24_15 0 3490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 3594 392 (by decide +kernel)) (Block.ok.part holds24_15 0 3490 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_13 3671 316) (Block.part data24_14 0 3594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 3671 316 (by decide +kernel)) (Block.ok.part holds24_14 0 3594 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_12 3886 100) (Block.part data24_13 0 3671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 3886 100 (by decide +kernel)) (Block.ok.part holds24_13 0 3671 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.part data24_12 89 3797)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_12 89 3797 (by decide +kernel))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_11 153 3833) (Block.part data24_12 0 89))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 153 3833 (by decide +kernel)) (Block.ok.part holds24_12 0 89 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_10 289 3698) (Block.part data24_11 0 153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 289 3698 (by decide +kernel)) (Block.ok.part holds24_11 0 153 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_9 535 3451) (Block.part data24_10 0 289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 535 3451 (by decide +kernel)) (Block.ok.part holds24_10 0 289 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_8 577 3409) (Block.part data24_9 0 535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 577 3409 (by decide +kernel)) (Block.ok.part holds24_9 0 535 (by decide +kernel)))
