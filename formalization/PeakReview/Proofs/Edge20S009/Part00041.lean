module

public import PeakReview.Proofs.Edge20S009.Part00034

/-! Terminal root 20. The kernel checks every transition on 168,488 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 3486 492) (Block.part data18_4 0 3389))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3486 492 (by decide +kernel)) (Block.ok.part holds18_4 0 3389 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 3758 220) (Block.part data18_3 0 3486))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3758 220 (by decide +kernel)) (Block.ok.part holds18_3 0 3486 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 3844 134) (Block.part data18_2 0 3758))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3844 134 (by decide +kernel)) (Block.ok.part holds18_2 0 3758 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3868 110) (Block.part data18_1 0 3844))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3868 110 (by decide +kernel)) (Block.ok.part holds18_1 0 3844 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3868)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3868 (by decide +kernel))

theorem holds16_40 : Block.ok 20 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_41 3823 182) data17_42)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 3823 182 (by decide +kernel)) holds17_42)

theorem holds16_39 : Block.ok 20 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_40 3698 307) (Block.part data17_41 0 3823))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 3698 307 (by decide +kernel)) (Block.ok.part holds17_41 0 3823 (by decide +kernel)))

theorem holds16_38 : Block.ok 20 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_39 3683 322) (Block.part data17_40 0 3698))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 3683 322 (by decide +kernel)) (Block.ok.part holds17_40 0 3698 (by decide +kernel)))

theorem holds16_37 : Block.ok 20 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_38 3516 489) (Block.part data17_39 0 3683))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 3516 489 (by decide +kernel)) (Block.ok.part holds17_39 0 3683 (by decide +kernel)))

theorem holds16_36 : Block.ok 20 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_37 3502 504) (Block.part data17_38 0 3516))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 3502 504 (by decide +kernel)) (Block.ok.part holds17_38 0 3516 (by decide +kernel)))

theorem holds16_35 : Block.ok 20 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_36 3449 556) (Block.part data17_37 0 3502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 3449 556 (by decide +kernel)) (Block.ok.part holds17_37 0 3502 (by decide +kernel)))

theorem holds16_34 : Block.ok 20 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_35 3639 366) (Block.part data17_36 0 3449))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 3639 366 (by decide +kernel)) (Block.ok.part holds17_36 0 3449 (by decide +kernel)))

theorem holds16_33 : Block.ok 20 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_34 3619 386) (Block.part data17_35 0 3639))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 3619 386 (by decide +kernel)) (Block.ok.part holds17_35 0 3639 (by decide +kernel)))

theorem holds16_32 : Block.ok 20 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_33 3355 650) (Block.part data17_34 0 3619))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 3355 650 (by decide +kernel)) (Block.ok.part holds17_34 0 3619 (by decide +kernel)))

theorem holds16_31 : Block.ok 20 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_32 3167 839) (Block.part data17_33 0 3355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 3167 839 (by decide +kernel)) (Block.ok.part holds17_33 0 3355 (by decide +kernel)))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_31 3040 965) (Block.part data17_32 0 3167))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 3040 965 (by decide +kernel)) (Block.ok.part holds17_32 0 3167 (by decide +kernel)))

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_30 3004 1001) (Block.part data17_31 0 3040))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3004 1001 (by decide +kernel)) (Block.ok.part holds17_31 0 3040 (by decide +kernel)))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_29 2824 1181) (Block.part data17_30 0 3004))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 2824 1181 (by decide +kernel)) (Block.ok.part holds17_30 0 3004 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_28 2561 1444) (Block.part data17_29 0 2824))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2561 1444 (by decide +kernel)) (Block.ok.part holds17_29 0 2824 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_27 2495 1510) (Block.part data17_28 0 2561))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 2495 1510 (by decide +kernel)) (Block.ok.part holds17_28 0 2561 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_26 2221 1785) (Block.part data17_27 0 2495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 2221 1785 (by decide +kernel)) (Block.ok.part holds17_27 0 2495 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_25 1966 2039) (Block.part data17_26 0 2221))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 1966 2039 (by decide +kernel)) (Block.ok.part holds17_26 0 2221 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_24 1616 2389) (Block.part data17_25 0 1966))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 1616 2389 (by decide +kernel)) (Block.ok.part holds17_25 0 1966 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_23 1313 2692) (Block.part data17_24 0 1616))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 1313 2692 (by decide +kernel)) (Block.ok.part holds17_24 0 1616 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_22 983 3022) (Block.part data17_23 0 1313))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 983 3022 (by decide +kernel)) (Block.ok.part holds17_23 0 1313 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_21 847 3159) (Block.part data17_22 0 983))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 847 3159 (by decide +kernel)) (Block.ok.part holds17_22 0 983 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_20 905 3100) (Block.part data17_21 0 847))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 905 3100 (by decide +kernel)) (Block.ok.part holds17_21 0 847 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_19 951 3054) (Block.part data17_20 0 905))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 951 3054 (by decide +kernel)) (Block.ok.part holds17_20 0 905 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_18 1105 2900) (Block.part data17_19 0 951))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1105 2900 (by decide +kernel)) (Block.ok.part holds17_19 0 951 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_17 1044 2961) (Block.part data17_18 0 1105))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1044 2961 (by decide +kernel)) (Block.ok.part holds17_18 0 1105 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_16 1136 2870) (Block.part data17_17 0 1044))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1136 2870 (by decide +kernel)) (Block.ok.part holds17_17 0 1044 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_15 1225 2780) (Block.part data17_16 0 1136))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1225 2780 (by decide +kernel)) (Block.ok.part holds17_16 0 1136 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_14 1227 2778) (Block.part data17_15 0 1225))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1227 2778 (by decide +kernel)) (Block.ok.part holds17_15 0 1225 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_13 1001 3004) (Block.part data17_14 0 1227))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1001 3004 (by decide +kernel)) (Block.ok.part holds17_14 0 1227 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 565 3440) (Block.part data17_13 0 1001))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 565 3440 (by decide +kernel)) (Block.ok.part holds17_13 0 1001 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 91 3914) (Block.part data17_12 0 565))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 91 3914 (by decide +kernel)) (Block.ok.part holds17_12 0 565 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 3621 384) (Block.add data17_10 (Block.part data17_11 0 91)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3621 384 (by decide +kernel)) (Block.ok.add holds17_10 (Block.ok.part holds17_11 0 91 (by decide +kernel))))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 3167 838) (Block.part data17_9 0 3621))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3167 838 (by decide +kernel)) (Block.ok.part holds17_9 0 3621 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 2635 1370) (Block.part data17_8 0 3167))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2635 1370 (by decide +kernel)) (Block.ok.part holds17_8 0 3167 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 2123 1882) (Block.part data17_7 0 2635))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2123 1882 (by decide +kernel)) (Block.ok.part holds17_7 0 2635 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 1557 2449) (Block.part data17_6 0 2123))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1557 2449 (by decide +kernel)) (Block.ok.part holds17_6 0 2123 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 1075 2930) (Block.part data17_5 0 1557))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1075 2930 (by decide +kernel)) (Block.ok.part holds17_5 0 1557 (by decide +kernel)))
