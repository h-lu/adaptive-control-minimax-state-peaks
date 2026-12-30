module

public import PeakReview.Proofs.Edge16S045.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,930 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S045
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 3057 685) (Block.part data25_1 0 2297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3057 685 (by decide +kernel)) (Block.ok.part holds25_1 0 2297 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 3057)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 3057 (by decide +kernel))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_11 3945 77) data24_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 3945 77 (by decide +kernel)) holds24_12)

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_10 3899 123) (Block.part data24_11 0 3945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 3899 123 (by decide +kernel)) (Block.ok.part holds24_11 0 3945 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_9 3934 88) (Block.part data24_10 0 3899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 3934 88 (by decide +kernel)) (Block.ok.part holds24_10 0 3899 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_8 4020 2) (Block.part data24_9 0 3934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 4020 2 (by decide +kernel)) (Block.ok.part holds24_9 0 3934 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.part data24_8 91 3929)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_8 91 3929 (by decide +kernel))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_7 216 3806) (Block.part data24_8 0 91))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 216 3806 (by decide +kernel)) (Block.ok.part holds24_8 0 91 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_6 359 3662) (Block.part data24_7 0 216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 359 3662 (by decide +kernel)) (Block.ok.part holds24_7 0 216 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_5 605 3417) (Block.part data24_6 0 359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 605 3417 (by decide +kernel)) (Block.ok.part holds24_6 0 359 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_4 1096 2926) (Block.part data24_5 0 605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1096 2926 (by decide +kernel)) (Block.ok.part holds24_5 0 605 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_3 1606 2416) (Block.part data24_4 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1606 2416 (by decide +kernel)) (Block.ok.part holds24_4 0 1096 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 2523 1499) (Block.part data24_3 0 1606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2523 1499 (by decide +kernel)) (Block.ok.part holds24_3 0 1606 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 3653 369) (Block.part data24_2 0 2523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3653 369 (by decide +kernel)) (Block.ok.part holds24_2 0 2523 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.part data24_1 1103 2550)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 1103 2550 (by decide +kernel))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2608 1413) (Block.part data24_1 0 1103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2608 1413 (by decide +kernel)) (Block.ok.part holds24_1 0 1103 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2608)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2608 (by decide +kernel))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.part data23_14 207 3729)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_14 207 3729 (by decide +kernel))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_13 130 3806) (Block.part data23_14 0 207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 130 3806 (by decide +kernel)) (Block.ok.part holds23_14 0 207 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_12 53 3882) (Block.part data23_13 0 130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 53 3882 (by decide +kernel)) (Block.ok.part holds23_13 0 130 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_11 57 3879) (Block.part data23_12 0 53))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 57 3879 (by decide +kernel)) (Block.ok.part holds23_12 0 53 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_10 74 3861) (Block.part data23_11 0 57))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 74 3861 (by decide +kernel)) (Block.ok.part holds23_11 0 57 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_9 281 3655) (Block.part data23_10 0 74))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 281 3655 (by decide +kernel)) (Block.ok.part holds23_10 0 74 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_8 630 3306) (Block.part data23_9 0 281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 630 3306 (by decide +kernel)) (Block.ok.part holds23_9 0 281 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_7 1074 2861) (Block.part data23_8 0 630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1074 2861 (by decide +kernel)) (Block.ok.part holds23_8 0 630 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_6 1588 2348) (Block.part data23_7 0 1074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1588 2348 (by decide +kernel)) (Block.ok.part holds23_7 0 1074 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_5 2179 1756) (Block.part data23_6 0 1588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2179 1756 (by decide +kernel)) (Block.ok.part holds23_6 0 1588 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_4 3219 717) (Block.part data23_5 0 2179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3219 717 (by decide +kernel)) (Block.ok.part holds23_5 0 2179 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.part data23_4 448 2771)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 448 2771 (by decide +kernel))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_3 1685 2251) (Block.part data23_4 0 448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 1685 2251 (by decide +kernel)) (Block.ok.part holds23_4 0 448 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_2 3271 664) (Block.part data23_3 0 1685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3271 664 (by decide +kernel)) (Block.ok.part holds23_3 0 1685 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.part data23_2 904 2367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 904 2367 (by decide +kernel))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 2535 1401) (Block.part data23_2 0 904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2535 1401 (by decide +kernel)) (Block.ok.part holds23_2 0 904 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.part data23_1 355 2180)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 355 2180 (by decide +kernel))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2081 1854) (Block.part data23_1 0 355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2081 1854 (by decide +kernel)) (Block.ok.part holds23_1 0 355 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2081)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2081 (by decide +kernel))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.part data22_18 47 3888)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_18 47 3888 (by decide +kernel))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_16 3906 29) (Block.add data22_17 (Block.part data22_18 0 47)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 3906 29 (by decide +kernel)) (Block.ok.add holds22_17 (Block.ok.part holds22_18 0 47 (by decide +kernel))))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_15 3770 164) (Block.part data22_16 0 3906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3770 164 (by decide +kernel)) (Block.ok.part holds22_16 0 3906 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_14 3571 363) (Block.part data22_15 0 3770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3571 363 (by decide +kernel)) (Block.ok.part holds22_15 0 3770 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_13 3439 496) (Block.part data22_14 0 3571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 3439 496 (by decide +kernel)) (Block.ok.part holds22_14 0 3571 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_12 3530 404) (Block.part data22_13 0 3439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 3530 404 (by decide +kernel)) (Block.ok.part holds22_13 0 3439 (by decide +kernel)))
