module

public import PeakReview.Proofs.Edge16S048.Part00034

/-! Terminal root 16. The kernel checks every transition on 165,842 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_23 1508 2518) (Block.part data23_24 0 992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 1508 2518 (by decide +kernel)) (Block.ok.part holds23_24 0 992 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_22 2020 2006) (Block.part data23_23 0 1508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 2020 2006 (by decide +kernel)) (Block.ok.part holds23_23 0 1508 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_21 2601 1425) (Block.part data23_22 0 2020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 2601 1425 (by decide +kernel)) (Block.ok.part holds23_22 0 2020 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_20 3327 698) (Block.part data23_21 0 2601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 3327 698 (by decide +kernel)) (Block.ok.part holds23_21 0 2601 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_19 3987 39) (Block.part data23_20 0 3327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 3987 39 (by decide +kernel)) (Block.ok.part holds23_20 0 3327 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.part data23_19 664 3323)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_19 664 3323 (by decide +kernel))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_18 1472 2554) (Block.part data23_19 0 664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 1472 2554 (by decide +kernel)) (Block.ok.part holds23_19 0 664 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_17 2251 1775) (Block.part data23_18 0 1472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 2251 1775 (by decide +kernel)) (Block.ok.part holds23_18 0 1472 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_16 2924 1102) (Block.part data23_17 0 2251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 2924 1102 (by decide +kernel)) (Block.ok.part holds23_17 0 2251 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_15 3535 491) (Block.part data23_16 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 3535 491 (by decide +kernel)) (Block.ok.part holds23_16 0 2924 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.part data23_15 30 3505)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_15 30 3505 (by decide +kernel))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_14 544 3482) (Block.part data23_15 0 30))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 544 3482 (by decide +kernel)) (Block.ok.part holds23_15 0 30 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_13 1052 2973) (Block.part data23_14 0 544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 1052 2973 (by decide +kernel)) (Block.ok.part holds23_14 0 544 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_12 1597 2429) (Block.part data23_13 0 1052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 1597 2429 (by decide +kernel)) (Block.ok.part holds23_13 0 1052 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_11 2310 1716) (Block.part data23_12 0 1597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 2310 1716 (by decide +kernel)) (Block.ok.part holds23_12 0 1597 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_10 2913 1113) (Block.part data23_11 0 2310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2913 1113 (by decide +kernel)) (Block.ok.part holds23_11 0 2310 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_9 3518 508) (Block.part data23_10 0 2913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 3518 508 (by decide +kernel)) (Block.ok.part holds23_10 0 2913 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.part data23_9 49 3469)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_9 49 3469 (by decide +kernel))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 373 3653) (Block.part data23_9 0 49))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 373 3653 (by decide +kernel)) (Block.ok.part holds23_9 0 49 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 603 3423) (Block.part data23_8 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 603 3423 (by decide +kernel)) (Block.ok.part holds23_8 0 373 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 772 3253) (Block.part data23_7 0 603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 772 3253 (by decide +kernel)) (Block.ok.part holds23_7 0 603 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 1364 2662) (Block.part data23_6 0 772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1364 2662 (by decide +kernel)) (Block.ok.part holds23_6 0 772 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 2103 1923) (Block.part data23_5 0 1364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2103 1923 (by decide +kernel)) (Block.ok.part holds23_5 0 1364 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2451 1575) (Block.part data23_4 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2451 1575 (by decide +kernel)) (Block.ok.part holds23_4 0 2103 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2805 1221) (Block.part data23_3 0 2451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2805 1221 (by decide +kernel)) (Block.ok.part holds23_3 0 2451 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3222 804) (Block.part data23_2 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3222 804 (by decide +kernel)) (Block.ok.part holds23_2 0 2805 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3768 257) (Block.part data23_1 0 3222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3768 257 (by decide +kernel)) (Block.ok.part holds23_1 0 3222 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3768)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3768 (by decide +kernel))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.part data22_30 339 3602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_30 339 3602 (by decide +kernel))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_29 540 3400) (Block.part data22_30 0 339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 540 3400 (by decide +kernel)) (Block.ok.part holds22_30 0 339 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_28 659 3281) (Block.part data22_29 0 540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 659 3281 (by decide +kernel)) (Block.ok.part holds22_29 0 540 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_27 814 3126) (Block.part data22_28 0 659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 814 3126 (by decide +kernel)) (Block.ok.part holds22_28 0 659 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_26 958 2982) (Block.part data22_27 0 814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 958 2982 (by decide +kernel)) (Block.ok.part holds22_27 0 814 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_25 1323 2618) (Block.part data22_26 0 958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 1323 2618 (by decide +kernel)) (Block.ok.part holds22_26 0 958 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_24 1847 2093) (Block.part data22_25 0 1323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 1847 2093 (by decide +kernel)) (Block.ok.part holds22_25 0 1323 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_23 2304 1636) (Block.part data22_24 0 1847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 2304 1636 (by decide +kernel)) (Block.ok.part holds22_24 0 1847 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_22 2929 1011) (Block.part data22_23 0 2304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 2929 1011 (by decide +kernel)) (Block.ok.part holds22_23 0 2304 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_21 3685 255) (Block.part data22_22 0 2929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 3685 255 (by decide +kernel)) (Block.ok.part holds22_22 0 2929 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.part data22_21 698 2987)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_21 698 2987 (by decide +kernel))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_20 1642 2299) (Block.part data22_21 0 698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 1642 2299 (by decide +kernel)) (Block.ok.part holds22_21 0 698 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_19 2671 1269) (Block.part data22_20 0 1642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2671 1269 (by decide +kernel)) (Block.ok.part holds22_20 0 1642 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_18 3554 386) (Block.part data22_19 0 2671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 3554 386 (by decide +kernel)) (Block.ok.part holds22_19 0 2671 (by decide +kernel)))
