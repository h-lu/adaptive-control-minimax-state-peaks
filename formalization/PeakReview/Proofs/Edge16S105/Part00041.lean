module

public import PeakReview.Proofs.Edge16S105.Part00034

/-! Terminal root 16. The kernel checks every transition on 165,848 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3807 130) (Block.part data23_2 0 3511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3807 130 (by decide +kernel)) (Block.ok.part holds23_2 0 3511 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3892 45) (Block.part data23_1 0 3807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3892 45 (by decide +kernel)) (Block.ok.part holds23_1 0 3807 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3892)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3892 (by decide +kernel))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.part data22_35 1976 2003)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_35 1976 2003 (by decide +kernel))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_34 3324 655) (Block.part data22_35 0 1976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3324 655 (by decide +kernel)) (Block.ok.part holds22_35 0 1976 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.part data22_34 348 2976)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_34 348 2976 (by decide +kernel))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_33 1258 2721) (Block.part data22_34 0 348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 1258 2721 (by decide +kernel)) (Block.ok.part holds22_34 0 348 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_32 2035 1943) (Block.part data22_33 0 1258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 2035 1943 (by decide +kernel)) (Block.ok.part holds22_33 0 1258 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_31 2798 1181) (Block.part data22_32 0 2035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 2798 1181 (by decide +kernel)) (Block.ok.part holds22_32 0 2035 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_30 3772 207) (Block.part data22_31 0 2798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 3772 207 (by decide +kernel)) (Block.ok.part holds22_31 0 2798 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.part data22_30 756 3016)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_30 756 3016 (by decide +kernel))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_29 1655 2324) (Block.part data22_30 0 756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 1655 2324 (by decide +kernel)) (Block.ok.part holds22_30 0 756 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_28 2677 1301) (Block.part data22_29 0 1655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 2677 1301 (by decide +kernel)) (Block.ok.part holds22_29 0 1655 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_27 3636 343) (Block.part data22_28 0 2677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 3636 343 (by decide +kernel)) (Block.ok.part holds22_28 0 2677 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.part data22_27 631 3005)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_27 631 3005 (by decide +kernel))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_26 1793 2186) (Block.part data22_27 0 631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1793 2186 (by decide +kernel)) (Block.ok.part holds22_27 0 631 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_25 3078 901) (Block.part data22_26 0 1793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 3078 901 (by decide +kernel)) (Block.ok.part holds22_26 0 1793 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.part data22_25 444 2634)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_25 444 2634 (by decide +kernel))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_24 1682 2296) (Block.part data22_25 0 444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 1682 2296 (by decide +kernel)) (Block.ok.part holds22_25 0 444 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_23 3044 935) (Block.part data22_24 0 1682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 3044 935 (by decide +kernel)) (Block.ok.part holds22_24 0 1682 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.part data22_23 460 2584)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_23 460 2584 (by decide +kernel))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_22 1774 2205) (Block.part data22_23 0 460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 1774 2205 (by decide +kernel)) (Block.ok.part holds22_23 0 460 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_21 3136 843) (Block.part data22_22 0 1774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 3136 843 (by decide +kernel)) (Block.ok.part holds22_22 0 1774 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.part data22_21 307 2829)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_21 307 2829 (by decide +kernel))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_20 1354 2624) (Block.part data22_21 0 307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 1354 2624 (by decide +kernel)) (Block.ok.part holds22_21 0 307 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_19 2272 1707) (Block.part data22_20 0 1354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2272 1707 (by decide +kernel)) (Block.ok.part holds22_20 0 1354 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_18 3245 734) (Block.part data22_19 0 2272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 3245 734 (by decide +kernel)) (Block.ok.part holds22_19 0 2272 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.part data22_18 172 3073)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_18 172 3073 (by decide +kernel))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_17 896 3083) (Block.part data22_18 0 172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 896 3083 (by decide +kernel)) (Block.ok.part holds22_18 0 172 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_16 1586 2392) (Block.part data22_17 0 896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 1586 2392 (by decide +kernel)) (Block.ok.part holds22_17 0 896 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_15 2264 1715) (Block.part data22_16 0 1586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 2264 1715 (by decide +kernel)) (Block.ok.part holds22_16 0 1586 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_14 3068 911) (Block.part data22_15 0 2264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3068 911 (by decide +kernel)) (Block.ok.part holds22_15 0 2264 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_13 3917 62) (Block.part data22_14 0 3068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 3917 62 (by decide +kernel)) (Block.ok.part holds22_14 0 3068 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.part data22_13 743 3174)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_13 743 3174 (by decide +kernel))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_12 1400 2578) (Block.part data22_13 0 743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1400 2578 (by decide +kernel)) (Block.ok.part holds22_13 0 743 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_11 1887 2092) (Block.part data22_12 0 1400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1887 2092 (by decide +kernel)) (Block.ok.part holds22_12 0 1400 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_10 2337 1642) (Block.part data22_11 0 1887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2337 1642 (by decide +kernel)) (Block.ok.part holds22_11 0 1887 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 2678 1301) (Block.part data22_10 0 2337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2678 1301 (by decide +kernel)) (Block.ok.part holds22_10 0 2337 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 3161 817) (Block.part data22_9 0 2678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3161 817 (by decide +kernel)) (Block.ok.part holds22_9 0 2678 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 3628 351) (Block.part data22_8 0 3161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3628 351 (by decide +kernel)) (Block.ok.part holds22_8 0 3161 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.part data22_7 26 3602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 26 3602 (by decide +kernel))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 516 3463) (Block.part data22_7 0 26))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 516 3463 (by decide +kernel)) (Block.ok.part holds22_7 0 26 (by decide +kernel)))
