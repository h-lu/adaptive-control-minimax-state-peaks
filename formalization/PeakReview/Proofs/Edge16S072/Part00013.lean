module

public import PeakReview.Proofs.Edge16S072.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,796 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S004.data0_5 2183 1842) (Block.part Edge16S072S004.data0_6 0 2145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S004.holds0_5 2183 1842 (by decide +kernel)) (Block.ok.part Edge16S072S004.holds0_6 0 2145 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S004.data0_4 2352 1673) (Block.part Edge16S072S004.data0_5 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S004.holds0_4 2352 1673 (by decide +kernel)) (Block.ok.part Edge16S072S004.holds0_5 0 2183 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S004.data0_3 2458 1568) (Block.part Edge16S072S004.data0_4 0 2352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S004.holds0_3 2458 1568 (by decide +kernel)) (Block.ok.part Edge16S072S004.holds0_4 0 2352 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S004.data0_2 2454 1571) (Block.part Edge16S072S004.data0_3 0 2458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S004.holds0_2 2454 1571 (by decide +kernel)) (Block.ok.part Edge16S072S004.holds0_3 0 2458 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S004.data0_1 2430 1595) (Block.part Edge16S072S004.data0_2 0 2454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S004.holds0_1 2430 1595 (by decide +kernel)) (Block.ok.part Edge16S072S004.holds0_2 0 2454 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S004.data0_0 2276 1749) (Block.part Edge16S072S004.data0_1 0 2430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S004.holds0_0 2276 1749 (by decide +kernel)) (Block.ok.part Edge16S072S004.holds0_1 0 2430 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S003.data0_11 2405 1621) (Block.part Edge16S072S004.data0_0 0 2276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S003.holds0_11 2405 1621 (by decide +kernel)) (Block.ok.part Edge16S072S004.holds0_0 0 2276 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S003.data0_10 2507 1518) (Block.part Edge16S072S003.data0_11 0 2405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S003.holds0_10 2507 1518 (by decide +kernel)) (Block.ok.part Edge16S072S003.holds0_11 0 2405 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S003.data0_9 2668 1357) (Block.part Edge16S072S003.data0_10 0 2507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S003.holds0_9 2668 1357 (by decide +kernel)) (Block.ok.part Edge16S072S003.holds0_10 0 2507 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S003.data0_8 3105 920) (Block.part Edge16S072S003.data0_9 0 2668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S003.holds0_8 3105 920 (by decide +kernel)) (Block.ok.part Edge16S072S003.holds0_9 0 2668 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S003.data0_7 3618 408) (Block.part Edge16S072S003.data0_8 0 3105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S003.holds0_7 3618 408 (by decide +kernel)) (Block.ok.part Edge16S072S003.holds0_8 0 3105 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S003.data0_6 3874 151) (Block.part Edge16S072S003.data0_7 0 3618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S003.holds0_6 3874 151 (by decide +kernel)) (Block.ok.part Edge16S072S003.holds0_7 0 3618 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S003.data0_5 4009 16) (Block.part Edge16S072S003.data0_6 0 3874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S003.holds0_5 4009 16 (by decide +kernel)) (Block.ok.part Edge16S072S003.holds0_6 0 3874 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S003.data0_4 3977 48) (Block.part Edge16S072S003.data0_5 0 4009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S003.holds0_4 3977 48 (by decide +kernel)) (Block.ok.part Edge16S072S003.holds0_5 0 4009 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S003.data0_3 3938 88) (Block.part Edge16S072S003.data0_4 0 3977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S003.holds0_3 3938 88 (by decide +kernel)) (Block.ok.part Edge16S072S003.holds0_4 0 3977 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S003.data0_2 3779 246) (Block.part Edge16S072S003.data0_3 0 3938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S003.holds0_2 3779 246 (by decide +kernel)) (Block.ok.part Edge16S072S003.holds0_3 0 3938 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S003.data0_1 3661 364) (Block.part Edge16S072S003.data0_2 0 3779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S003.holds0_1 3661 364 (by decide +kernel)) (Block.ok.part Edge16S072S003.holds0_2 0 3779 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S003.data0_0 3653 372) (Block.part Edge16S072S003.data0_1 0 3661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S003.holds0_0 3653 372 (by decide +kernel)) (Block.ok.part Edge16S072S003.holds0_1 0 3661 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S002.data0_11 3850 176) (Block.part Edge16S072S003.data0_0 0 3653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S002.holds0_11 3850 176 (by decide +kernel)) (Block.ok.part Edge16S072S003.holds0_0 0 3653 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.part Edge16S072S002.data0_11 37 3813)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S072S002.holds0_11 37 3813 (by decide +kernel))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S002.data0_10 250 3775) (Block.part Edge16S072S002.data0_11 0 37))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S002.holds0_10 250 3775 (by decide +kernel)) (Block.ok.part Edge16S072S002.holds0_11 0 37 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S002.data0_9 365 3660) (Block.part Edge16S072S002.data0_10 0 250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S002.holds0_9 365 3660 (by decide +kernel)) (Block.ok.part Edge16S072S002.holds0_10 0 250 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S002.data0_8 406 3619) (Block.part Edge16S072S002.data0_9 0 365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S002.holds0_8 406 3619 (by decide +kernel)) (Block.ok.part Edge16S072S002.holds0_9 0 365 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S002.data0_7 613 3412) (Block.part Edge16S072S002.data0_8 0 406))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S002.holds0_7 613 3412 (by decide +kernel)) (Block.ok.part Edge16S072S002.holds0_8 0 406 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S002.data0_6 739 3286) (Block.part Edge16S072S002.data0_7 0 613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S002.holds0_6 739 3286 (by decide +kernel)) (Block.ok.part Edge16S072S002.holds0_7 0 613 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S002.data0_5 710 3316) (Block.part Edge16S072S002.data0_6 0 739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S002.holds0_5 710 3316 (by decide +kernel)) (Block.ok.part Edge16S072S002.holds0_6 0 739 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S002.data0_4 916 3109) (Block.part Edge16S072S002.data0_5 0 710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S002.holds0_4 916 3109 (by decide +kernel)) (Block.ok.part Edge16S072S002.holds0_5 0 710 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S002.data0_3 1194 2831) (Block.part Edge16S072S002.data0_4 0 916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S002.holds0_3 1194 2831 (by decide +kernel)) (Block.ok.part Edge16S072S002.holds0_4 0 916 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S002.data0_2 1550 2475) (Block.part Edge16S072S002.data0_3 0 1194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S002.holds0_2 1550 2475 (by decide +kernel)) (Block.ok.part Edge16S072S002.holds0_3 0 1194 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S002.data0_1 1896 2129) (Block.part Edge16S072S002.data0_2 0 1550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S002.holds0_1 1896 2129 (by decide +kernel)) (Block.ok.part Edge16S072S002.holds0_2 0 1550 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S002.data0_0 2161 1864) (Block.part Edge16S072S002.data0_1 0 1896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S002.holds0_0 2161 1864 (by decide +kernel)) (Block.ok.part Edge16S072S002.holds0_1 0 1896 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S001.data0_11 2584 1442) (Block.part Edge16S072S002.data0_0 0 2161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S001.holds0_11 2584 1442 (by decide +kernel)) (Block.ok.part Edge16S072S002.holds0_0 0 2161 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S001.data0_10 3091 934) (Block.part Edge16S072S001.data0_11 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S001.holds0_10 3091 934 (by decide +kernel)) (Block.ok.part Edge16S072S001.holds0_11 0 2584 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S001.data0_9 3778 247) (Block.part Edge16S072S001.data0_10 0 3091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S001.holds0_9 3778 247 (by decide +kernel)) (Block.ok.part Edge16S072S001.holds0_10 0 3091 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.part Edge16S072S001.data0_9 408 3370)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S072S001.holds0_9 408 3370 (by decide +kernel))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S001.data0_8 1068 2957) (Block.part Edge16S072S001.data0_9 0 408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S001.holds0_8 1068 2957 (by decide +kernel)) (Block.ok.part Edge16S072S001.holds0_9 0 408 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S001.data0_7 1946 2080) (Block.part Edge16S072S001.data0_8 0 1068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S001.holds0_7 1946 2080 (by decide +kernel)) (Block.ok.part Edge16S072S001.holds0_8 0 1068 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S001.data0_6 2824 1201) (Block.part Edge16S072S001.data0_7 0 1946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S001.holds0_6 2824 1201 (by decide +kernel)) (Block.ok.part Edge16S072S001.holds0_7 0 1946 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S001.data0_5 3673 352) (Block.part Edge16S072S001.data0_6 0 2824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S001.holds0_5 3673 352 (by decide +kernel)) (Block.ok.part Edge16S072S001.holds0_6 0 2824 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.part Edge16S072S001.data0_5 463 3210)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S072S001.holds0_5 463 3210 (by decide +kernel))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S001.data0_4 1132 2893) (Block.part Edge16S072S001.data0_5 0 463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S001.holds0_4 1132 2893 (by decide +kernel)) (Block.ok.part Edge16S072S001.holds0_5 0 463 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S072S001.data0_3 1707 2319) (Block.part Edge16S072S001.data0_4 0 1132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S072S001.holds0_3 1707 2319 (by decide +kernel)) (Block.ok.part Edge16S072S001.holds0_4 0 1132 (by decide +kernel)))
