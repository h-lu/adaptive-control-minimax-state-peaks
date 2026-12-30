module

public import PeakReview.Proofs.Edge16S069.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,683 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S000.data0_10 904 3098) (Block.part Edge16S069S001.data0_0 0 575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S000.holds0_10 904 3098 (by decide +kernel)) (Block.ok.part Edge16S069S001.holds0_0 0 575 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S000.data0_9 1189 2813) (Block.part Edge16S069S000.data0_10 0 904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S000.holds0_9 1189 2813 (by decide +kernel)) (Block.ok.part Edge16S069S000.holds0_10 0 904 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S000.data0_8 1438 2563) (Block.part Edge16S069S000.data0_9 0 1189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S000.holds0_8 1438 2563 (by decide +kernel)) (Block.ok.part Edge16S069S000.holds0_9 0 1189 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S000.data0_7 1866 2136) (Block.part Edge16S069S000.data0_8 0 1438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S000.holds0_7 1866 2136 (by decide +kernel)) (Block.ok.part Edge16S069S000.holds0_8 0 1438 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S000.data0_6 2389 1612) (Block.part Edge16S069S000.data0_7 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S000.holds0_6 2389 1612 (by decide +kernel)) (Block.ok.part Edge16S069S000.holds0_7 0 1866 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S000.data0_5 3287 715) (Block.part Edge16S069S000.data0_6 0 2389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S000.holds0_5 3287 715 (by decide +kernel)) (Block.ok.part Edge16S069S000.holds0_6 0 2389 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.part Edge16S069S000.data0_5 419 2868)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S069S000.holds0_5 419 2868 (by decide +kernel))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S000.data0_4 1579 2422) (Block.part Edge16S069S000.data0_5 0 419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S000.holds0_4 1579 2422 (by decide +kernel)) (Block.ok.part Edge16S069S000.holds0_5 0 419 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S000.data0_3 2582 1420) (Block.part Edge16S069S000.data0_4 0 1579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S000.holds0_3 2582 1420 (by decide +kernel)) (Block.ok.part Edge16S069S000.holds0_4 0 1579 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S000.data0_2 3582 419) (Block.part Edge16S069S000.data0_3 0 2582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S000.holds0_2 3582 419 (by decide +kernel)) (Block.ok.part Edge16S069S000.holds0_3 0 2582 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part Edge16S069S000.data0_2 831 2751)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S069S000.holds0_2 831 2751 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S000.data0_1 1959 2043) (Block.part Edge16S069S000.data0_2 0 831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S000.holds0_1 1959 2043 (by decide +kernel)) (Block.ok.part Edge16S069S000.holds0_2 0 831 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S000.data0_0 3071 930) (Block.part Edge16S069S000.data0_1 0 1959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S000.holds0_0 3071 930 (by decide +kernel)) (Block.ok.part Edge16S069S000.holds0_1 0 1959 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part Edge16S069S000.data0_0 0 3071)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S069S000.holds0_0 0 3071 (by decide +kernel))

theorem holds21_60 : Block.ok 16 data21_60 :=
  Block.pass (b := (Block.add (Block.part data22_54 3575 401) data22_55)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_54 3575 401 (by decide +kernel)) holds22_55)

theorem holds21_59 : Block.ok 16 data21_59 :=
  Block.pass (b := (Block.add (Block.part data22_53 3347 629) (Block.part data22_54 0 3575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_53 3347 629 (by decide +kernel)) (Block.ok.part holds22_54 0 3575 (by decide +kernel)))

theorem holds21_58 : Block.ok 16 data21_58 :=
  Block.pass (b := (Block.add (Block.part data22_52 3235 741) (Block.part data22_53 0 3347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_52 3235 741 (by decide +kernel)) (Block.ok.part holds22_53 0 3347 (by decide +kernel)))

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.add (Block.part data22_51 3011 965) (Block.part data22_52 0 3235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_51 3011 965 (by decide +kernel)) (Block.ok.part holds22_52 0 3235 (by decide +kernel)))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.add (Block.part data22_50 2889 1087) (Block.part data22_51 0 3011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 2889 1087 (by decide +kernel)) (Block.ok.part holds22_51 0 3011 (by decide +kernel)))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part data22_49 2909 1067) (Block.part data22_50 0 2889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 2909 1067 (by decide +kernel)) (Block.ok.part holds22_50 0 2889 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part data22_48 2940 1036) (Block.part data22_49 0 2909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 2940 1036 (by decide +kernel)) (Block.ok.part holds22_49 0 2909 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_47 2939 1038) (Block.part data22_48 0 2940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 2939 1038 (by decide +kernel)) (Block.ok.part holds22_48 0 2940 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_46 2980 996) (Block.part data22_47 0 2939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 2980 996 (by decide +kernel)) (Block.ok.part holds22_47 0 2939 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_45 3020 956) (Block.part data22_46 0 2980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 3020 956 (by decide +kernel)) (Block.ok.part holds22_46 0 2980 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_44 2973 1003) (Block.part data22_45 0 3020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 2973 1003 (by decide +kernel)) (Block.ok.part holds22_45 0 3020 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_43 3026 950) (Block.part data22_44 0 2973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 3026 950 (by decide +kernel)) (Block.ok.part holds22_44 0 2973 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_42 3007 969) (Block.part data22_43 0 3026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 3007 969 (by decide +kernel)) (Block.ok.part holds22_43 0 3026 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_41 3047 929) (Block.part data22_42 0 3007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 3047 929 (by decide +kernel)) (Block.ok.part holds22_42 0 3007 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_40 3138 838) (Block.part data22_41 0 3047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 3138 838 (by decide +kernel)) (Block.ok.part holds22_41 0 3047 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_39 3078 899) (Block.part data22_40 0 3138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 3078 899 (by decide +kernel)) (Block.ok.part holds22_40 0 3138 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_38 3106 870) (Block.part data22_39 0 3078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 3106 870 (by decide +kernel)) (Block.ok.part holds22_39 0 3078 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_37 3205 771) (Block.part data22_38 0 3106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 3205 771 (by decide +kernel)) (Block.ok.part holds22_38 0 3106 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_36 3187 789) (Block.part data22_37 0 3205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 3187 789 (by decide +kernel)) (Block.ok.part holds22_37 0 3205 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_35 3186 790) (Block.part data22_36 0 3187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 3186 790 (by decide +kernel)) (Block.ok.part holds22_36 0 3187 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_34 3225 751) (Block.part data22_35 0 3186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 3225 751 (by decide +kernel)) (Block.ok.part holds22_35 0 3186 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_33 3267 709) (Block.part data22_34 0 3225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 3267 709 (by decide +kernel)) (Block.ok.part holds22_34 0 3225 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_32 3389 587) (Block.part data22_33 0 3267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 3389 587 (by decide +kernel)) (Block.ok.part holds22_33 0 3267 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_31 3542 435) (Block.part data22_32 0 3389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 3542 435 (by decide +kernel)) (Block.ok.part holds22_32 0 3389 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_30 3741 235) (Block.part data22_31 0 3542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 3741 235 (by decide +kernel)) (Block.ok.part holds22_31 0 3542 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_29 3939 37) (Block.part data22_30 0 3741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 3939 37 (by decide +kernel)) (Block.ok.part holds22_30 0 3741 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.part data22_29 49 3890)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_29 49 3890 (by decide +kernel))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_28 221 3755) (Block.part data22_29 0 49))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 221 3755 (by decide +kernel)) (Block.ok.part holds22_29 0 49 (by decide +kernel)))
