module

public import PeakReview.Proofs.Edge16S098.Part00020

/-! Terminal root 16. The kernel checks every transition on 165,898 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S098
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 1943 2064) (Block.part data25_2 0 1192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 1943 2064 (by decide +kernel)) (Block.ok.part holds25_2 0 1192 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 2699 1307) (Block.part data25_1 0 1943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 2699 1307 (by decide +kernel)) (Block.ok.part holds25_1 0 1943 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2699)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2699 (by decide +kernel))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_32 3685 242) data24_33)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 3685 242 (by decide +kernel)) holds24_33)

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_31 3481 447) (Block.part data24_32 0 3685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 3481 447 (by decide +kernel)) (Block.ok.part holds24_32 0 3685 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_30 3487 440) (Block.part data24_31 0 3481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 3487 440 (by decide +kernel)) (Block.ok.part holds24_31 0 3481 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_29 3613 315) (Block.part data24_30 0 3487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 3613 315 (by decide +kernel)) (Block.ok.part holds24_30 0 3487 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_28 3800 127) (Block.part data24_29 0 3613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 3800 127 (by decide +kernel)) (Block.ok.part holds24_29 0 3613 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_27 3874 53) (Block.part data24_28 0 3800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 3874 53 (by decide +kernel)) (Block.ok.part holds24_28 0 3800 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.part data24_27 36 3838)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_27 36 3838 (by decide +kernel))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_25 3920 7) (Block.add data24_26 (Block.part data24_27 0 36)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 3920 7 (by decide +kernel)) (Block.ok.add holds24_26 (Block.ok.part holds24_27 0 36 (by decide +kernel))))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_24 3797 131) (Block.part data24_25 0 3920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 3797 131 (by decide +kernel)) (Block.ok.part holds24_25 0 3920 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_23 3875 52) (Block.part data24_24 0 3797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 3875 52 (by decide +kernel)) (Block.ok.part holds24_24 0 3797 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.part data24_23 112 3763)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_23 112 3763 (by decide +kernel))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_22 321 3606) (Block.part data24_23 0 112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 321 3606 (by decide +kernel)) (Block.ok.part holds24_23 0 112 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_21 523 3405) (Block.part data24_22 0 321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 523 3405 (by decide +kernel)) (Block.ok.part holds24_22 0 321 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_20 747 3180) (Block.part data24_21 0 523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 747 3180 (by decide +kernel)) (Block.ok.part holds24_21 0 523 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_19 942 2986) (Block.part data24_20 0 747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 942 2986 (by decide +kernel)) (Block.ok.part holds24_20 0 747 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_18 1059 2868) (Block.part data24_19 0 942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 1059 2868 (by decide +kernel)) (Block.ok.part holds24_19 0 942 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_17 1239 2688) (Block.part data24_18 0 1059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 1239 2688 (by decide +kernel)) (Block.ok.part holds24_18 0 1059 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_16 1612 2316) (Block.part data24_17 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 1612 2316 (by decide +kernel)) (Block.ok.part holds24_17 0 1239 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_15 2143 1784) (Block.part data24_16 0 1612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 2143 1784 (by decide +kernel)) (Block.ok.part holds24_16 0 1612 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_14 2684 1244) (Block.part data24_15 0 2143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 2684 1244 (by decide +kernel)) (Block.ok.part holds24_15 0 2143 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_13 3178 749) (Block.part data24_14 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 3178 749 (by decide +kernel)) (Block.ok.part holds24_14 0 2684 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_12 3461 467) (Block.part data24_13 0 3178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 3461 467 (by decide +kernel)) (Block.ok.part holds24_13 0 3178 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_11 3848 79) (Block.part data24_12 0 3461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 3848 79 (by decide +kernel)) (Block.ok.part holds24_12 0 3461 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.part data24_11 122 3726)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_11 122 3726 (by decide +kernel))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_10 399 3528) (Block.part data24_11 0 122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 399 3528 (by decide +kernel)) (Block.ok.part holds24_11 0 122 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_9 836 3092) (Block.part data24_10 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 836 3092 (by decide +kernel)) (Block.ok.part holds24_10 0 399 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_8 1621 2306) (Block.part data24_9 0 836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 1621 2306 (by decide +kernel)) (Block.ok.part holds24_9 0 836 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_7 2252 1676) (Block.part data24_8 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 2252 1676 (by decide +kernel)) (Block.ok.part holds24_8 0 1621 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_6 2592 1335) (Block.part data24_7 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 2592 1335 (by decide +kernel)) (Block.ok.part holds24_7 0 2252 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_5 2972 955) (Block.part data24_6 0 2592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 2972 955 (by decide +kernel)) (Block.ok.part holds24_6 0 2592 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_4 3538 390) (Block.part data24_5 0 2972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 3538 390 (by decide +kernel)) (Block.ok.part holds24_5 0 2972 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.part data24_4 96 3442)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 96 3442 (by decide +kernel))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 520 3407) (Block.part data24_4 0 96))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 520 3407 (by decide +kernel)) (Block.ok.part holds24_4 0 96 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 1090 2838) (Block.part data24_3 0 520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1090 2838 (by decide +kernel)) (Block.ok.part holds24_3 0 520 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 1819 2108) (Block.part data24_2 0 1090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1819 2108 (by decide +kernel)) (Block.ok.part holds24_2 0 1090 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2718 1209) (Block.part data24_1 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2718 1209 (by decide +kernel)) (Block.ok.part holds24_1 0 1819 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2718)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2718 (by decide +kernel))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_35 3533 419) data23_36)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 3533 419 (by decide +kernel)) holds23_36)

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_34 3281 671) (Block.part data23_35 0 3533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 3281 671 (by decide +kernel)) (Block.ok.part holds23_35 0 3533 (by decide +kernel)))
