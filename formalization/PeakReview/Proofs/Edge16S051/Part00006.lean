module

public import PeakReview.Proofs.Edge16S051S000.Part00010
public import PeakReview.Proofs.Edge16S051S001.Part00011
public import PeakReview.Proofs.Edge16S051S002.Part00010
public import PeakReview.Proofs.Edge16S051S003.Part00008
public import PeakReview.Proofs.Edge16S051S004.Part00006
public import PeakReview.Proofs.Edge16S051S005.Part00006
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S051.Data

/-! Terminal root 16. The kernel checks every transition on 167,088 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds24_55 : Block.ok 16 data24_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S005.data0_9 2853 1135) Edge16S051S005.data0_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S005.holds0_9 2853 1135 (by decide +kernel)) Edge16S051S005.holds0_10)

theorem holds24_54 : Block.ok 16 data24_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S005.data0_8 2110 1878) (Block.part Edge16S051S005.data0_9 0 2853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S005.holds0_8 2110 1878 (by decide +kernel)) (Block.ok.part Edge16S051S005.holds0_9 0 2853 (by decide +kernel)))

theorem holds24_53 : Block.ok 16 data24_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S005.data0_7 1698 2290) (Block.part Edge16S051S005.data0_8 0 2110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S005.holds0_7 1698 2290 (by decide +kernel)) (Block.ok.part Edge16S051S005.holds0_8 0 2110 (by decide +kernel)))

theorem holds24_52 : Block.ok 16 data24_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S005.data0_6 1572 2416) (Block.part Edge16S051S005.data0_7 0 1698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S005.holds0_6 1572 2416 (by decide +kernel)) (Block.ok.part Edge16S051S005.holds0_7 0 1698 (by decide +kernel)))

theorem holds24_51 : Block.ok 16 data24_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S005.data0_5 1267 2721) (Block.part Edge16S051S005.data0_6 0 1572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S005.holds0_5 1267 2721 (by decide +kernel)) (Block.ok.part Edge16S051S005.holds0_6 0 1572 (by decide +kernel)))

theorem holds24_50 : Block.ok 16 data24_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S005.data0_4 891 3097) (Block.part Edge16S051S005.data0_5 0 1267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S005.holds0_4 891 3097 (by decide +kernel)) (Block.ok.part Edge16S051S005.holds0_5 0 1267 (by decide +kernel)))

theorem holds24_49 : Block.ok 16 data24_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S005.data0_3 600 3388) (Block.part Edge16S051S005.data0_4 0 891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S005.holds0_3 600 3388 (by decide +kernel)) (Block.ok.part Edge16S051S005.holds0_4 0 891 (by decide +kernel)))

theorem holds24_48 : Block.ok 16 data24_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S005.data0_2 376 3612) (Block.part Edge16S051S005.data0_3 0 600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S005.holds0_2 376 3612 (by decide +kernel)) (Block.ok.part Edge16S051S005.holds0_3 0 600 (by decide +kernel)))

theorem holds24_47 : Block.ok 16 data24_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S005.data0_1 84 3904) (Block.part Edge16S051S005.data0_2 0 376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S005.holds0_1 84 3904 (by decide +kernel)) (Block.ok.part Edge16S051S005.holds0_2 0 376 (by decide +kernel)))

theorem holds24_46 : Block.ok 16 data24_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S004.data0_10 3742 246) (Block.add Edge16S051S005.data0_0 (Block.part Edge16S051S005.data0_1 0 84)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S004.holds0_10 3742 246 (by decide +kernel)) (Block.ok.add Edge16S051S005.holds0_0 (Block.ok.part Edge16S051S005.holds0_1 0 84 (by decide +kernel))))

theorem holds24_45 : Block.ok 16 data24_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S004.data0_9 3503 485) (Block.part Edge16S051S004.data0_10 0 3742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S004.holds0_9 3503 485 (by decide +kernel)) (Block.ok.part Edge16S051S004.holds0_10 0 3742 (by decide +kernel)))

theorem holds24_44 : Block.ok 16 data24_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S004.data0_8 3174 814) (Block.part Edge16S051S004.data0_9 0 3503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S004.holds0_8 3174 814 (by decide +kernel)) (Block.ok.part Edge16S051S004.holds0_9 0 3503 (by decide +kernel)))

theorem holds24_43 : Block.ok 16 data24_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S004.data0_7 3065 923) (Block.part Edge16S051S004.data0_8 0 3174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S004.holds0_7 3065 923 (by decide +kernel)) (Block.ok.part Edge16S051S004.holds0_8 0 3174 (by decide +kernel)))

theorem holds24_42 : Block.ok 16 data24_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S004.data0_6 2922 1066) (Block.part Edge16S051S004.data0_7 0 3065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S004.holds0_6 2922 1066 (by decide +kernel)) (Block.ok.part Edge16S051S004.holds0_7 0 3065 (by decide +kernel)))

theorem holds24_41 : Block.ok 16 data24_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S004.data0_5 2773 1215) (Block.part Edge16S051S004.data0_6 0 2922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S004.holds0_5 2773 1215 (by decide +kernel)) (Block.ok.part Edge16S051S004.holds0_6 0 2922 (by decide +kernel)))

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S004.data0_4 2640 1348) (Block.part Edge16S051S004.data0_5 0 2773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S004.holds0_4 2640 1348 (by decide +kernel)) (Block.ok.part Edge16S051S004.holds0_5 0 2773 (by decide +kernel)))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S004.data0_3 2520 1468) (Block.part Edge16S051S004.data0_4 0 2640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S004.holds0_3 2520 1468 (by decide +kernel)) (Block.ok.part Edge16S051S004.holds0_4 0 2640 (by decide +kernel)))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S004.data0_2 2248 1740) (Block.part Edge16S051S004.data0_3 0 2520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S004.holds0_2 2248 1740 (by decide +kernel)) (Block.ok.part Edge16S051S004.holds0_3 0 2520 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S004.data0_1 1771 2217) (Block.part Edge16S051S004.data0_2 0 2248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S004.holds0_1 1771 2217 (by decide +kernel)) (Block.ok.part Edge16S051S004.holds0_2 0 2248 (by decide +kernel)))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S004.data0_0 1298 2689) (Block.part Edge16S051S004.data0_1 0 1771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S004.holds0_0 1298 2689 (by decide +kernel)) (Block.ok.part Edge16S051S004.holds0_1 0 1771 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S003.data0_10 863 3125) (Block.part Edge16S051S004.data0_0 0 1298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S003.holds0_10 863 3125 (by decide +kernel)) (Block.ok.part Edge16S051S004.holds0_0 0 1298 (by decide +kernel)))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S003.data0_9 314 3674) (Block.part Edge16S051S003.data0_10 0 863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S003.holds0_9 314 3674 (by decide +kernel)) (Block.ok.part Edge16S051S003.holds0_10 0 863 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S003.data0_7 3836 152) (Block.add Edge16S051S003.data0_8 (Block.part Edge16S051S003.data0_9 0 314)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S003.holds0_7 3836 152 (by decide +kernel)) (Block.ok.add Edge16S051S003.holds0_8 (Block.ok.part Edge16S051S003.holds0_9 0 314 (by decide +kernel))))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S003.data0_6 3558 430) (Block.part Edge16S051S003.data0_7 0 3836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S003.holds0_6 3558 430 (by decide +kernel)) (Block.ok.part Edge16S051S003.holds0_7 0 3836 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S003.data0_5 3072 916) (Block.part Edge16S051S003.data0_6 0 3558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S003.holds0_5 3072 916 (by decide +kernel)) (Block.ok.part Edge16S051S003.holds0_6 0 3558 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S003.data0_4 2614 1374) (Block.part Edge16S051S003.data0_5 0 3072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S003.holds0_4 2614 1374 (by decide +kernel)) (Block.ok.part Edge16S051S003.holds0_5 0 3072 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S003.data0_3 2087 1901) (Block.part Edge16S051S003.data0_4 0 2614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S003.holds0_3 2087 1901 (by decide +kernel)) (Block.ok.part Edge16S051S003.holds0_4 0 2614 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S003.data0_2 1656 2332) (Block.part Edge16S051S003.data0_3 0 2087))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S003.holds0_2 1656 2332 (by decide +kernel)) (Block.ok.part Edge16S051S003.holds0_3 0 2087 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S003.data0_1 1212 2776) (Block.part Edge16S051S003.data0_2 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S003.holds0_1 1212 2776 (by decide +kernel)) (Block.ok.part Edge16S051S003.holds0_2 0 1656 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S003.data0_0 734 3253) (Block.part Edge16S051S003.data0_1 0 1212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S003.holds0_0 734 3253 (by decide +kernel)) (Block.ok.part Edge16S051S003.holds0_1 0 1212 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S002.data0_9 3968 20) (Block.add Edge16S051S002.data0_10 (Block.part Edge16S051S003.data0_0 0 734)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S002.holds0_9 3968 20 (by decide +kernel)) (Block.ok.add Edge16S051S002.holds0_10 (Block.ok.part Edge16S051S003.holds0_0 0 734 (by decide +kernel))))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S002.data0_8 3073 915) (Block.part Edge16S051S002.data0_9 0 3968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S002.holds0_8 3073 915 (by decide +kernel)) (Block.ok.part Edge16S051S002.holds0_9 0 3968 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S002.data0_7 2357 1631) (Block.part Edge16S051S002.data0_8 0 3073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S002.holds0_7 2357 1631 (by decide +kernel)) (Block.ok.part Edge16S051S002.holds0_8 0 3073 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S002.data0_6 1729 2259) (Block.part Edge16S051S002.data0_7 0 2357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S002.holds0_6 1729 2259 (by decide +kernel)) (Block.ok.part Edge16S051S002.holds0_7 0 2357 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S002.data0_5 785 3203) (Block.part Edge16S051S002.data0_6 0 1729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S002.holds0_5 785 3203 (by decide +kernel)) (Block.ok.part Edge16S051S002.holds0_6 0 1729 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S002.data0_3 3559 429) (Block.add Edge16S051S002.data0_4 (Block.part Edge16S051S002.data0_5 0 785)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S002.holds0_3 3559 429 (by decide +kernel)) (Block.ok.add Edge16S051S002.holds0_4 (Block.ok.part Edge16S051S002.holds0_5 0 785 (by decide +kernel))))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S002.data0_2 2432 1556) (Block.part Edge16S051S002.data0_3 0 3559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S002.holds0_2 2432 1556 (by decide +kernel)) (Block.ok.part Edge16S051S002.holds0_3 0 3559 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S002.data0_1 1262 2726) (Block.part Edge16S051S002.data0_2 0 2432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S002.holds0_1 1262 2726 (by decide +kernel)) (Block.ok.part Edge16S051S002.holds0_2 0 2432 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S002.data0_0 142 3846) (Block.part Edge16S051S002.data0_1 0 1262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S002.holds0_0 142 3846 (by decide +kernel)) (Block.ok.part Edge16S051S002.holds0_1 0 1262 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S001.data0_9 2978 1010) (Block.add Edge16S051S001.data0_10 (Block.part Edge16S051S002.data0_0 0 142)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S001.holds0_9 2978 1010 (by decide +kernel)) (Block.ok.add Edge16S051S001.holds0_10 (Block.ok.part Edge16S051S002.holds0_0 0 142 (by decide +kernel))))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S001.data0_8 1853 2135) (Block.part Edge16S051S001.data0_9 0 2978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S001.holds0_8 1853 2135 (by decide +kernel)) (Block.ok.part Edge16S051S001.holds0_9 0 2978 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S051S001.data0_7 661 3327) (Block.part Edge16S051S001.data0_8 0 1853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S051S001.holds0_7 661 3327 (by decide +kernel)) (Block.ok.part Edge16S051S001.holds0_8 0 1853 (by decide +kernel)))
