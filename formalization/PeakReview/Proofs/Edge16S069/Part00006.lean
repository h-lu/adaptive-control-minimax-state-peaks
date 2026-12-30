module

public import PeakReview.Proofs.Edge16S069S000.Part00006
public import PeakReview.Proofs.Edge16S069S001.Part00009
public import PeakReview.Proofs.Edge16S069S002.Part00013
public import PeakReview.Proofs.Edge16S069S003.Part00013
public import PeakReview.Proofs.Edge16S069S004.Part00018
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S069.Data

/-! Terminal root 16. The kernel checks every transition on 166,998 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds22_55 : Block.ok 16 data22_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S004.data0_9 3633 369) Edge16S069S004.data0_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S004.holds0_9 3633 369 (by decide +kernel)) Edge16S069S004.holds0_10)

theorem holds22_54 : Block.ok 16 data22_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S004.data0_8 3131 870) (Block.part Edge16S069S004.data0_9 0 3633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S004.holds0_8 3131 870 (by decide +kernel)) (Block.ok.part Edge16S069S004.holds0_9 0 3633 (by decide +kernel)))

theorem holds22_53 : Block.ok 16 data22_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S004.data0_7 2706 1296) (Block.part Edge16S069S004.data0_8 0 3131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S004.holds0_7 2706 1296 (by decide +kernel)) (Block.ok.part Edge16S069S004.holds0_8 0 3131 (by decide +kernel)))

theorem holds22_52 : Block.ok 16 data22_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S004.data0_6 2315 1687) (Block.part Edge16S069S004.data0_7 0 2706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S004.holds0_6 2315 1687 (by decide +kernel)) (Block.ok.part Edge16S069S004.holds0_7 0 2706 (by decide +kernel)))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S004.data0_5 2112 1889) (Block.part Edge16S069S004.data0_6 0 2315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S004.holds0_5 2112 1889 (by decide +kernel)) (Block.ok.part Edge16S069S004.holds0_6 0 2315 (by decide +kernel)))

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S004.data0_4 1967 2035) (Block.part Edge16S069S004.data0_5 0 2112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S004.holds0_4 1967 2035 (by decide +kernel)) (Block.ok.part Edge16S069S004.holds0_5 0 2112 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S004.data0_3 1676 2326) (Block.part Edge16S069S004.data0_4 0 1967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S004.holds0_3 1676 2326 (by decide +kernel)) (Block.ok.part Edge16S069S004.holds0_4 0 1967 (by decide +kernel)))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S004.data0_2 1246 2755) (Block.part Edge16S069S004.data0_3 0 1676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S004.holds0_2 1246 2755 (by decide +kernel)) (Block.ok.part Edge16S069S004.holds0_3 0 1676 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S004.data0_1 816 3186) (Block.part Edge16S069S004.data0_2 0 1246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S004.holds0_1 816 3186 (by decide +kernel)) (Block.ok.part Edge16S069S004.holds0_2 0 1246 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S004.data0_0 410 3591) (Block.part Edge16S069S004.data0_1 0 816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S004.holds0_0 410 3591 (by decide +kernel)) (Block.ok.part Edge16S069S004.holds0_1 0 816 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S003.data0_10 133 3869) (Block.part Edge16S069S004.data0_0 0 410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S003.holds0_10 133 3869 (by decide +kernel)) (Block.ok.part Edge16S069S004.holds0_0 0 410 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S003.data0_8 3806 195) (Block.add Edge16S069S003.data0_9 (Block.part Edge16S069S003.data0_10 0 133)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S003.holds0_8 3806 195 (by decide +kernel)) (Block.ok.add Edge16S069S003.holds0_9 (Block.ok.part Edge16S069S003.holds0_10 0 133 (by decide +kernel))))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S003.data0_7 3475 527) (Block.part Edge16S069S003.data0_8 0 3806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S003.holds0_7 3475 527 (by decide +kernel)) (Block.ok.part Edge16S069S003.holds0_8 0 3806 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S003.data0_6 3145 856) (Block.part Edge16S069S003.data0_7 0 3475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S003.holds0_6 3145 856 (by decide +kernel)) (Block.ok.part Edge16S069S003.holds0_7 0 3475 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S003.data0_5 2883 1119) (Block.part Edge16S069S003.data0_6 0 3145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S003.holds0_5 2883 1119 (by decide +kernel)) (Block.ok.part Edge16S069S003.holds0_6 0 3145 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S003.data0_4 2594 1407) (Block.part Edge16S069S003.data0_5 0 2883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S003.holds0_4 2594 1407 (by decide +kernel)) (Block.ok.part Edge16S069S003.holds0_5 0 2883 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S003.data0_3 2226 1776) (Block.part Edge16S069S003.data0_4 0 2594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S003.holds0_3 2226 1776 (by decide +kernel)) (Block.ok.part Edge16S069S003.holds0_4 0 2594 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S003.data0_2 1926 2075) (Block.part Edge16S069S003.data0_3 0 2226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S003.holds0_2 1926 2075 (by decide +kernel)) (Block.ok.part Edge16S069S003.holds0_3 0 2226 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S003.data0_1 1815 2187) (Block.part Edge16S069S003.data0_2 0 1926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S003.holds0_1 1815 2187 (by decide +kernel)) (Block.ok.part Edge16S069S003.holds0_2 0 1926 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S003.data0_0 1661 2340) (Block.part Edge16S069S003.data0_1 0 1815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S003.holds0_0 1661 2340 (by decide +kernel)) (Block.ok.part Edge16S069S003.holds0_1 0 1815 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S002.data0_10 1489 2513) (Block.part Edge16S069S003.data0_0 0 1661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S002.holds0_10 1489 2513 (by decide +kernel)) (Block.ok.part Edge16S069S003.holds0_0 0 1661 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S002.data0_9 1357 2645) (Block.part Edge16S069S002.data0_10 0 1489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S002.holds0_9 1357 2645 (by decide +kernel)) (Block.ok.part Edge16S069S002.holds0_10 0 1489 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S002.data0_8 1266 2735) (Block.part Edge16S069S002.data0_9 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S002.holds0_8 1266 2735 (by decide +kernel)) (Block.ok.part Edge16S069S002.holds0_9 0 1357 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S002.data0_7 1139 2863) (Block.part Edge16S069S002.data0_8 0 1266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S002.holds0_7 1139 2863 (by decide +kernel)) (Block.ok.part Edge16S069S002.holds0_8 0 1266 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S002.data0_6 844 3158) (Block.part Edge16S069S002.data0_7 0 1139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S002.holds0_6 844 3158 (by decide +kernel)) (Block.ok.part Edge16S069S002.holds0_7 0 1139 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S002.data0_5 636 3365) (Block.part Edge16S069S002.data0_6 0 844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S002.holds0_5 636 3365 (by decide +kernel)) (Block.ok.part Edge16S069S002.holds0_6 0 844 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S002.data0_4 269 3733) (Block.part Edge16S069S002.data0_5 0 636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S002.holds0_4 269 3733 (by decide +kernel)) (Block.ok.part Edge16S069S002.holds0_5 0 636 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S002.data0_2 3850 151) (Block.add Edge16S069S002.data0_3 (Block.part Edge16S069S002.data0_4 0 269)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S002.holds0_2 3850 151 (by decide +kernel)) (Block.ok.add Edge16S069S002.holds0_3 (Block.ok.part Edge16S069S002.holds0_4 0 269 (by decide +kernel))))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S002.data0_1 3537 465) (Block.part Edge16S069S002.data0_2 0 3850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S002.holds0_1 3537 465 (by decide +kernel)) (Block.ok.part Edge16S069S002.holds0_2 0 3850 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S002.data0_0 3415 586) (Block.part Edge16S069S002.data0_1 0 3537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S002.holds0_0 3415 586 (by decide +kernel)) (Block.ok.part Edge16S069S002.holds0_1 0 3537 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S001.data0_10 3135 867) (Block.part Edge16S069S002.data0_0 0 3415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S001.holds0_10 3135 867 (by decide +kernel)) (Block.ok.part Edge16S069S002.holds0_0 0 3415 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S001.data0_9 3088 914) (Block.part Edge16S069S001.data0_10 0 3135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S001.holds0_9 3088 914 (by decide +kernel)) (Block.ok.part Edge16S069S001.holds0_10 0 3135 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S001.data0_8 3161 840) (Block.part Edge16S069S001.data0_9 0 3088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S001.holds0_8 3161 840 (by decide +kernel)) (Block.ok.part Edge16S069S001.holds0_9 0 3088 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S001.data0_7 3373 629) (Block.part Edge16S069S001.data0_8 0 3161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S001.holds0_7 3373 629 (by decide +kernel)) (Block.ok.part Edge16S069S001.holds0_8 0 3161 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S001.data0_6 3589 412) (Block.part Edge16S069S001.data0_7 0 3373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S001.holds0_6 3589 412 (by decide +kernel)) (Block.ok.part Edge16S069S001.holds0_7 0 3373 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S001.data0_5 3696 306) (Block.part Edge16S069S001.data0_6 0 3589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S001.holds0_5 3696 306 (by decide +kernel)) (Block.ok.part Edge16S069S001.holds0_6 0 3589 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S001.data0_4 3695 306) (Block.part Edge16S069S001.data0_5 0 3696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S001.holds0_4 3695 306 (by decide +kernel)) (Block.ok.part Edge16S069S001.holds0_5 0 3696 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S001.data0_3 3936 66) (Block.part Edge16S069S001.data0_4 0 3695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S001.holds0_3 3936 66 (by decide +kernel)) (Block.ok.part Edge16S069S001.holds0_4 0 3695 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.part Edge16S069S001.data0_3 33 3903)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S069S001.holds0_3 33 3903 (by decide +kernel))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S001.data0_1 3978 24) (Block.add Edge16S069S001.data0_2 (Block.part Edge16S069S001.data0_3 0 33)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S001.holds0_1 3978 24 (by decide +kernel)) (Block.ok.add Edge16S069S001.holds0_2 (Block.ok.part Edge16S069S001.holds0_3 0 33 (by decide +kernel))))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.part Edge16S069S001.data0_1 185 3793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S069S001.holds0_1 185 3793 (by decide +kernel))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S069S001.data0_0 575 3426) (Block.part Edge16S069S001.data0_1 0 185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S069S001.holds0_0 575 3426 (by decide +kernel)) (Block.ok.part Edge16S069S001.holds0_1 0 185 (by decide +kernel)))
