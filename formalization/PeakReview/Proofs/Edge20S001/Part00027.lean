module

public import PeakReview.Proofs.Edge20S001.Part00020

/-! Terminal root 20. The kernel checks every transition on 164,730 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_9 3846 65) (Block.part data18_10 0 3454))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3846 65 (by decide +kernel)) (Block.ok.part holds18_10 0 3454 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.part data18_9 395 3451)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_9 395 3451 (by decide +kernel))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_8 746 3164) (Block.part data18_9 0 395))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 746 3164 (by decide +kernel)) (Block.ok.part holds18_9 0 395 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_7 1042 2869) (Block.part data18_8 0 746))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1042 2869 (by decide +kernel)) (Block.ok.part holds18_8 0 746 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_6 1446 2465) (Block.part data18_7 0 1042))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1446 2465 (by decide +kernel)) (Block.ok.part holds18_7 0 1042 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_5 1955 1955) (Block.part data18_6 0 1446))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1955 1955 (by decide +kernel)) (Block.ok.part holds18_6 0 1446 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_4 2503 1408) (Block.part data18_5 0 1955))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2503 1408 (by decide +kernel)) (Block.ok.part holds18_5 0 1955 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_3 3275 636) (Block.part data18_4 0 2503))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3275 636 (by decide +kernel)) (Block.ok.part holds18_4 0 2503 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.part data18_3 49 3226)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_3 49 3226 (by decide +kernel))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 713 3197) (Block.part data18_3 0 49))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 713 3197 (by decide +kernel)) (Block.ok.part holds18_3 0 49 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 1560 2351) (Block.part data18_2 0 713))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1560 2351 (by decide +kernel)) (Block.ok.part holds18_2 0 713 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2603 1307) (Block.part data18_1 0 1560))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2603 1307 (by decide +kernel)) (Block.ok.part holds18_1 0 1560 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 2603)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 2603 (by decide +kernel))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_29 3123 810) data17_30)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 3123 810 (by decide +kernel)) holds17_30)

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_28 2543 1390) (Block.part data17_29 0 3123))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2543 1390 (by decide +kernel)) (Block.ok.part holds17_29 0 3123 (by decide +kernel)))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_27 2031 1902) (Block.part data17_28 0 2543))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 2031 1902 (by decide +kernel)) (Block.ok.part holds17_28 0 2543 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_26 1616 2317) (Block.part data17_27 0 2031))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 1616 2317 (by decide +kernel)) (Block.ok.part holds17_27 0 2031 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_25 1258 2675) (Block.part data17_26 0 1616))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 1258 2675 (by decide +kernel)) (Block.ok.part holds17_26 0 1616 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_24 845 3088) (Block.part data17_25 0 1258))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 845 3088 (by decide +kernel)) (Block.ok.part holds17_25 0 1258 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_23 515 3418) (Block.part data17_24 0 845))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 515 3418 (by decide +kernel)) (Block.ok.part holds17_24 0 845 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_22 249 3684) (Block.part data17_23 0 515))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 249 3684 (by decide +kernel)) (Block.ok.part holds17_23 0 515 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_21 91 3842) (Block.part data17_22 0 249))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 91 3842 (by decide +kernel)) (Block.ok.part holds17_22 0 249 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_20 56 3876) (Block.part data17_21 0 91))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 56 3876 (by decide +kernel)) (Block.ok.part holds17_21 0 91 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_19 125 3808) (Block.part data17_20 0 56))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 125 3808 (by decide +kernel)) (Block.ok.part holds17_20 0 56 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_18 199 3734) (Block.part data17_19 0 125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 199 3734 (by decide +kernel)) (Block.ok.part holds17_19 0 125 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_17 237 3696) (Block.part data17_18 0 199))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 237 3696 (by decide +kernel)) (Block.ok.part holds17_18 0 199 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_16 229 3704) (Block.part data17_17 0 237))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 229 3704 (by decide +kernel)) (Block.ok.part holds17_17 0 237 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_15 254 3679) (Block.part data17_16 0 229))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 254 3679 (by decide +kernel)) (Block.ok.part holds17_16 0 229 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_14 184 3749) (Block.part data17_15 0 254))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 184 3749 (by decide +kernel)) (Block.ok.part holds17_15 0 254 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_13 35 3898) (Block.part data17_14 0 184))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 35 3898 (by decide +kernel)) (Block.ok.part holds17_14 0 184 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_12 24 3909) (Block.part data17_13 0 35))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 24 3909 (by decide +kernel)) (Block.ok.part holds17_13 0 35 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_11 176 3757) (Block.part data17_12 0 24))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 176 3757 (by decide +kernel)) (Block.ok.part holds17_12 0 24 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_10 351 3581) (Block.part data17_11 0 176))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 351 3581 (by decide +kernel)) (Block.ok.part holds17_11 0 176 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_9 484 3449) (Block.part data17_10 0 351))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 484 3449 (by decide +kernel)) (Block.ok.part holds17_10 0 351 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_8 581 3352) (Block.part data17_9 0 484))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 581 3352 (by decide +kernel)) (Block.ok.part holds17_9 0 484 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 665 3268) (Block.part data17_8 0 581))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 665 3268 (by decide +kernel)) (Block.ok.part holds17_8 0 581 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 784 3149) (Block.part data17_7 0 665))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 784 3149 (by decide +kernel)) (Block.ok.part holds17_7 0 665 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 1022 2911) (Block.part data17_6 0 784))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1022 2911 (by decide +kernel)) (Block.ok.part holds17_6 0 784 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 1375 2558) (Block.part data17_5 0 1022))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1375 2558 (by decide +kernel)) (Block.ok.part holds17_5 0 1022 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 1820 2113) (Block.part data17_4 0 1375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1820 2113 (by decide +kernel)) (Block.ok.part holds17_4 0 1375 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 2382 1551) (Block.part data17_3 0 1820))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2382 1551 (by decide +kernel)) (Block.ok.part holds17_3 0 1820 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 2747 1186) (Block.part data17_2 0 2382))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 2747 1186 (by decide +kernel)) (Block.ok.part holds17_2 0 2382 (by decide +kernel)))
