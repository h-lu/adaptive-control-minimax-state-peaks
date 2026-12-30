module

public import PeakReview.Proofs.Edge16S040.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,988 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S040
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 2198 1789) (Block.part data25_4 0 1798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2198 1789 (by decide +kernel)) (Block.ok.part holds25_4 0 1798 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 2494 1494) (Block.part data25_3 0 2198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2494 1494 (by decide +kernel)) (Block.ok.part holds25_3 0 2198 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2687 1300) (Block.part data25_2 0 2494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2687 1300 (by decide +kernel)) (Block.ok.part holds25_2 0 2494 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2934 1053) (Block.part data25_1 0 2687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2934 1053 (by decide +kernel)) (Block.ok.part holds25_1 0 2687 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2934)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2934 (by decide +kernel))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_22 3499 417) data24_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 3499 417 (by decide +kernel)) holds24_23)

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_21 3527 388) (Block.part data24_22 0 3499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 3527 388 (by decide +kernel)) (Block.ok.part holds24_22 0 3499 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_20 3480 436) (Block.part data24_21 0 3527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 3480 436 (by decide +kernel)) (Block.ok.part holds24_21 0 3527 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_19 3423 493) (Block.part data24_20 0 3480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 3423 493 (by decide +kernel)) (Block.ok.part holds24_20 0 3480 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_18 3432 483) (Block.part data24_19 0 3423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 3432 483 (by decide +kernel)) (Block.ok.part holds24_19 0 3423 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_17 3573 343) (Block.part data24_18 0 3432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 3573 343 (by decide +kernel)) (Block.ok.part holds24_18 0 3432 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_16 3874 41) (Block.part data24_17 0 3573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 3874 41 (by decide +kernel)) (Block.ok.part holds24_17 0 3573 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.part data24_16 421 3453)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_16 421 3453 (by decide +kernel))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_15 1093 2823) (Block.part data24_16 0 421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 1093 2823 (by decide +kernel)) (Block.ok.part holds24_16 0 421 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_14 2054 1862) (Block.part data24_15 0 1093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 2054 1862 (by decide +kernel)) (Block.ok.part holds24_15 0 1093 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_13 3054 861) (Block.part data24_14 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 3054 861 (by decide +kernel)) (Block.ok.part holds24_14 0 2054 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_12 3772 144) (Block.part data24_13 0 3054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 3772 144 (by decide +kernel)) (Block.ok.part holds24_13 0 3054 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.part data24_12 440 3332)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_12 440 3332 (by decide +kernel))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_11 1068 2848) (Block.part data24_12 0 440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 1068 2848 (by decide +kernel)) (Block.ok.part holds24_12 0 440 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_10 1716 2199) (Block.part data24_11 0 1068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 1716 2199 (by decide +kernel)) (Block.ok.part holds24_11 0 1068 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_9 2302 1614) (Block.part data24_10 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 2302 1614 (by decide +kernel)) (Block.ok.part holds24_10 0 1716 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_8 2566 1349) (Block.part data24_9 0 2302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 2566 1349 (by decide +kernel)) (Block.ok.part holds24_9 0 2302 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_7 3069 847) (Block.part data24_8 0 2566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 3069 847 (by decide +kernel)) (Block.ok.part holds24_8 0 2566 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_6 3595 321) (Block.part data24_7 0 3069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 3595 321 (by decide +kernel)) (Block.ok.part holds24_7 0 3069 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 3824 91) (Block.part data24_6 0 3595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 3824 91 (by decide +kernel)) (Block.ok.part holds24_6 0 3595 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.part data24_5 97 3727)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_5 97 3727 (by decide +kernel))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 252 3664) (Block.part data24_5 0 97))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 252 3664 (by decide +kernel)) (Block.ok.part holds24_5 0 97 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 248 3668) (Block.part data24_4 0 252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 248 3668 (by decide +kernel)) (Block.ok.part holds24_4 0 252 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 177 3738) (Block.part data24_3 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 177 3738 (by decide +kernel)) (Block.ok.part holds24_3 0 248 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3839 76) (Block.add data24_1 (Block.part data24_2 0 177)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3839 76 (by decide +kernel)) (Block.ok.add holds24_1 (Block.ok.part holds24_2 0 177 (by decide +kernel))))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3839)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3839 (by decide +kernel))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.part data23_25 37 3963)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_25 37 3963 (by decide +kernel))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_24 175 3824) (Block.part data23_25 0 37))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 175 3824 (by decide +kernel)) (Block.ok.part holds23_25 0 37 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_23 335 3664) (Block.part data23_24 0 175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 335 3664 (by decide +kernel)) (Block.ok.part holds23_24 0 175 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_22 609 3390) (Block.part data23_23 0 335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 609 3390 (by decide +kernel)) (Block.ok.part holds23_23 0 335 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_21 902 3098) (Block.part data23_22 0 609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 902 3098 (by decide +kernel)) (Block.ok.part holds23_22 0 609 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_20 1259 2740) (Block.part data23_21 0 902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 1259 2740 (by decide +kernel)) (Block.ok.part holds23_21 0 902 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_19 1656 2343) (Block.part data23_20 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 1656 2343 (by decide +kernel)) (Block.ok.part holds23_20 0 1259 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_18 2193 1806) (Block.part data23_19 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 2193 1806 (by decide +kernel)) (Block.ok.part holds23_19 0 1656 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_17 2884 1116) (Block.part data23_18 0 2193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 2884 1116 (by decide +kernel)) (Block.ok.part holds23_18 0 2193 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_16 3719 280) (Block.part data23_17 0 2884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 3719 280 (by decide +kernel)) (Block.ok.part holds23_17 0 2884 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.part data23_16 442 3277)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_16 442 3277 (by decide +kernel))
