module

public import PeakReview.Proofs.Edge16S086S000.Part00012
public import PeakReview.Proofs.Edge16S086S001.Part00012
public import PeakReview.Proofs.Edge16S086S002.Part00013
public import PeakReview.Proofs.Edge16S086S003.Part00013
public import PeakReview.Proofs.Edge16S086S004.Part00014
public import PeakReview.Proofs.Edge16S086S005.Part00015
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S086.Data

/-! Terminal root 16. The kernel checks every transition on 167,603 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds21_75 : Block.ok 16 data21_75 :=
  Block.pass (b := (Block.part Edge16S086S005.data0_11 85 3678)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S086S005.holds0_11 85 3678 (by decide +kernel))

theorem holds21_74 : Block.ok 16 data21_74 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S005.data0_10 105 3658) (Block.part Edge16S086S005.data0_11 0 85))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S005.holds0_10 105 3658 (by decide +kernel)) (Block.ok.part Edge16S086S005.holds0_11 0 85 (by decide +kernel)))

theorem holds21_73 : Block.ok 16 data21_73 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S005.data0_9 152 3611) (Block.part Edge16S086S005.data0_10 0 105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S005.holds0_9 152 3611 (by decide +kernel)) (Block.ok.part Edge16S086S005.holds0_10 0 105 (by decide +kernel)))

theorem holds21_72 : Block.ok 16 data21_72 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S005.data0_8 140 3623) (Block.part Edge16S086S005.data0_9 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S005.holds0_8 140 3623 (by decide +kernel)) (Block.ok.part Edge16S086S005.holds0_9 0 152 (by decide +kernel)))

theorem holds21_71 : Block.ok 16 data21_71 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S005.data0_7 117 3646) (Block.part Edge16S086S005.data0_8 0 140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S005.holds0_7 117 3646 (by decide +kernel)) (Block.ok.part Edge16S086S005.holds0_8 0 140 (by decide +kernel)))

theorem holds21_70 : Block.ok 16 data21_70 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S005.data0_6 55 3708) (Block.part Edge16S086S005.data0_7 0 117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S005.holds0_6 55 3708 (by decide +kernel)) (Block.ok.part Edge16S086S005.holds0_7 0 117 (by decide +kernel)))

theorem holds21_69 : Block.ok 16 data21_69 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S005.data0_5 96 3667) (Block.part Edge16S086S005.data0_6 0 55))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S005.holds0_5 96 3667 (by decide +kernel)) (Block.ok.part Edge16S086S005.holds0_6 0 55 (by decide +kernel)))

theorem holds21_68 : Block.ok 16 data21_68 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S005.data0_4 185 3578) (Block.part Edge16S086S005.data0_5 0 96))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S005.holds0_4 185 3578 (by decide +kernel)) (Block.ok.part Edge16S086S005.holds0_5 0 96 (by decide +kernel)))

theorem holds21_67 : Block.ok 16 data21_67 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S005.data0_3 435 3328) (Block.part Edge16S086S005.data0_4 0 185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S005.holds0_3 435 3328 (by decide +kernel)) (Block.ok.part Edge16S086S005.holds0_4 0 185 (by decide +kernel)))

theorem holds21_66 : Block.ok 16 data21_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S005.data0_2 671 3092) (Block.part Edge16S086S005.data0_3 0 435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S005.holds0_2 671 3092 (by decide +kernel)) (Block.ok.part Edge16S086S005.holds0_3 0 435 (by decide +kernel)))

theorem holds21_65 : Block.ok 16 data21_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S005.data0_1 868 2895) (Block.part Edge16S086S005.data0_2 0 671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S005.holds0_1 868 2895 (by decide +kernel)) (Block.ok.part Edge16S086S005.holds0_2 0 671 (by decide +kernel)))

theorem holds21_64 : Block.ok 16 data21_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S005.data0_0 818 2944) (Block.part Edge16S086S005.data0_1 0 868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S005.holds0_0 818 2944 (by decide +kernel)) (Block.ok.part Edge16S086S005.holds0_1 0 868 (by decide +kernel)))

theorem holds21_63 : Block.ok 16 data21_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S004.data0_11 904 2859) (Block.part Edge16S086S005.data0_0 0 818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S004.holds0_11 904 2859 (by decide +kernel)) (Block.ok.part Edge16S086S005.holds0_0 0 818 (by decide +kernel)))

theorem holds21_62 : Block.ok 16 data21_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S004.data0_10 1040 2723) (Block.part Edge16S086S004.data0_11 0 904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S004.holds0_10 1040 2723 (by decide +kernel)) (Block.ok.part Edge16S086S004.holds0_11 0 904 (by decide +kernel)))

theorem holds21_61 : Block.ok 16 data21_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S004.data0_9 1152 2611) (Block.part Edge16S086S004.data0_10 0 1040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S004.holds0_9 1152 2611 (by decide +kernel)) (Block.ok.part Edge16S086S004.holds0_10 0 1040 (by decide +kernel)))

theorem holds21_60 : Block.ok 16 data21_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S004.data0_8 1353 2410) (Block.part Edge16S086S004.data0_9 0 1152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S004.holds0_8 1353 2410 (by decide +kernel)) (Block.ok.part Edge16S086S004.holds0_9 0 1152 (by decide +kernel)))

theorem holds21_59 : Block.ok 16 data21_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S004.data0_7 1509 2254) (Block.part Edge16S086S004.data0_8 0 1353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S004.holds0_7 1509 2254 (by decide +kernel)) (Block.ok.part Edge16S086S004.holds0_8 0 1353 (by decide +kernel)))

theorem holds21_58 : Block.ok 16 data21_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S004.data0_6 1664 2099) (Block.part Edge16S086S004.data0_7 0 1509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S004.holds0_6 1664 2099 (by decide +kernel)) (Block.ok.part Edge16S086S004.holds0_7 0 1509 (by decide +kernel)))

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S004.data0_5 1858 1905) (Block.part Edge16S086S004.data0_6 0 1664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S004.holds0_5 1858 1905 (by decide +kernel)) (Block.ok.part Edge16S086S004.holds0_6 0 1664 (by decide +kernel)))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S004.data0_4 2006 1757) (Block.part Edge16S086S004.data0_5 0 1858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S004.holds0_4 2006 1757 (by decide +kernel)) (Block.ok.part Edge16S086S004.holds0_5 0 1858 (by decide +kernel)))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S004.data0_3 2125 1638) (Block.part Edge16S086S004.data0_4 0 2006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S004.holds0_3 2125 1638 (by decide +kernel)) (Block.ok.part Edge16S086S004.holds0_4 0 2006 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S004.data0_2 2302 1461) (Block.part Edge16S086S004.data0_3 0 2125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S004.holds0_2 2302 1461 (by decide +kernel)) (Block.ok.part Edge16S086S004.holds0_3 0 2125 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S004.data0_1 2524 1239) (Block.part Edge16S086S004.data0_2 0 2302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S004.holds0_1 2524 1239 (by decide +kernel)) (Block.ok.part Edge16S086S004.holds0_2 0 2302 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S004.data0_0 2764 998) (Block.part Edge16S086S004.data0_1 0 2524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S004.holds0_0 2764 998 (by decide +kernel)) (Block.ok.part Edge16S086S004.holds0_1 0 2524 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S003.data0_11 3036 727) (Block.part Edge16S086S004.data0_0 0 2764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S003.holds0_11 3036 727 (by decide +kernel)) (Block.ok.part Edge16S086S004.holds0_0 0 2764 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S003.data0_10 3357 406) (Block.part Edge16S086S003.data0_11 0 3036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S003.holds0_10 3357 406 (by decide +kernel)) (Block.ok.part Edge16S086S003.holds0_11 0 3036 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S003.data0_9 3671 92) (Block.part Edge16S086S003.data0_10 0 3357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S003.holds0_9 3671 92 (by decide +kernel)) (Block.ok.part Edge16S086S003.holds0_10 0 3357 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.part Edge16S086S003.data0_9 225 3446)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S086S003.holds0_9 225 3446 (by decide +kernel))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S003.data0_8 553 3210) (Block.part Edge16S086S003.data0_9 0 225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S003.holds0_8 553 3210 (by decide +kernel)) (Block.ok.part Edge16S086S003.holds0_9 0 225 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S003.data0_7 676 3087) (Block.part Edge16S086S003.data0_8 0 553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S003.holds0_7 676 3087 (by decide +kernel)) (Block.ok.part Edge16S086S003.holds0_8 0 553 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S003.data0_6 853 2910) (Block.part Edge16S086S003.data0_7 0 676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S003.holds0_6 853 2910 (by decide +kernel)) (Block.ok.part Edge16S086S003.holds0_7 0 676 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S003.data0_5 1063 2700) (Block.part Edge16S086S003.data0_6 0 853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S003.holds0_5 1063 2700 (by decide +kernel)) (Block.ok.part Edge16S086S003.holds0_6 0 853 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S003.data0_4 1412 2351) (Block.part Edge16S086S003.data0_5 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S003.holds0_4 1412 2351 (by decide +kernel)) (Block.ok.part Edge16S086S003.holds0_5 0 1063 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S003.data0_3 1994 1769) (Block.part Edge16S086S003.data0_4 0 1412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S003.holds0_3 1994 1769 (by decide +kernel)) (Block.ok.part Edge16S086S003.holds0_4 0 1412 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S003.data0_2 2538 1225) (Block.part Edge16S086S003.data0_3 0 1994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S003.holds0_2 2538 1225 (by decide +kernel)) (Block.ok.part Edge16S086S003.holds0_3 0 1994 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S003.data0_1 3039 724) (Block.part Edge16S086S003.data0_2 0 2538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S003.holds0_1 3039 724 (by decide +kernel)) (Block.ok.part Edge16S086S003.holds0_2 0 2538 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S003.data0_0 3476 286) (Block.part Edge16S086S003.data0_1 0 3039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S003.holds0_0 3476 286 (by decide +kernel)) (Block.ok.part Edge16S086S003.holds0_1 0 3039 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.part Edge16S086S003.data0_0 32 3444)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S086S003.holds0_0 32 3444 (by decide +kernel))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S002.data0_11 254 3509) (Block.part Edge16S086S003.data0_0 0 32))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S002.holds0_11 254 3509 (by decide +kernel)) (Block.ok.part Edge16S086S003.holds0_0 0 32 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S002.data0_10 524 3239) (Block.part Edge16S086S002.data0_11 0 254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S002.holds0_10 524 3239 (by decide +kernel)) (Block.ok.part Edge16S086S002.holds0_11 0 254 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S002.data0_9 813 2950) (Block.part Edge16S086S002.data0_10 0 524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S002.holds0_9 813 2950 (by decide +kernel)) (Block.ok.part Edge16S086S002.holds0_10 0 524 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S086S002.data0_8 1145 2618) (Block.part Edge16S086S002.data0_9 0 813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S086S002.holds0_8 1145 2618 (by decide +kernel)) (Block.ok.part Edge16S086S002.holds0_9 0 813 (by decide +kernel)))
