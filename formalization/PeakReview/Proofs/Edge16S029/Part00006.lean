module

public import PeakReview.Proofs.Edge16S029S000.Part00005
public import PeakReview.Proofs.Edge16S029S001.Part00011
public import PeakReview.Proofs.Edge16S029S002.Part00012
public import PeakReview.Proofs.Edge16S029S003.Part00011
public import PeakReview.Proofs.Edge16S029S004.Part00011
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S029.Data

/-! Terminal root 16. The kernel checks every transition on 166,709 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds24_56 : Block.ok 16 data24_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S004.data0_11 3922 29) Edge16S029S004.data0_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S004.holds0_11 3922 29 (by decide +kernel)) Edge16S029S004.holds0_12)

theorem holds24_55 : Block.ok 16 data24_55 :=
  Block.pass (b := (Block.part Edge16S029S004.data0_11 175 3747)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S029S004.holds0_11 175 3747 (by decide +kernel))

theorem holds24_54 : Block.ok 16 data24_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S004.data0_10 266 3686) (Block.part Edge16S029S004.data0_11 0 175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S004.holds0_10 266 3686 (by decide +kernel)) (Block.ok.part Edge16S029S004.holds0_11 0 175 (by decide +kernel)))

theorem holds24_53 : Block.ok 16 data24_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S004.data0_9 247 3704) (Block.part Edge16S029S004.data0_10 0 266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S004.holds0_9 247 3704 (by decide +kernel)) (Block.ok.part Edge16S029S004.holds0_10 0 266 (by decide +kernel)))

theorem holds24_52 : Block.ok 16 data24_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S004.data0_8 281 3670) (Block.part Edge16S029S004.data0_9 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S004.holds0_8 281 3670 (by decide +kernel)) (Block.ok.part Edge16S029S004.holds0_9 0 247 (by decide +kernel)))

theorem holds24_51 : Block.ok 16 data24_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S004.data0_6 3923 28) (Block.add Edge16S029S004.data0_7 (Block.part Edge16S029S004.data0_8 0 281)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S004.holds0_6 3923 28 (by decide +kernel)) (Block.ok.add Edge16S029S004.holds0_7 (Block.ok.part Edge16S029S004.holds0_8 0 281 (by decide +kernel))))

theorem holds24_50 : Block.ok 16 data24_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S004.data0_5 3306 646) (Block.part Edge16S029S004.data0_6 0 3923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S004.holds0_5 3306 646 (by decide +kernel)) (Block.ok.part Edge16S029S004.holds0_6 0 3923 (by decide +kernel)))

theorem holds24_49 : Block.ok 16 data24_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S004.data0_4 2576 1375) (Block.part Edge16S029S004.data0_5 0 3306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S004.holds0_4 2576 1375 (by decide +kernel)) (Block.ok.part Edge16S029S004.holds0_5 0 3306 (by decide +kernel)))

theorem holds24_48 : Block.ok 16 data24_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S004.data0_3 1874 2077) (Block.part Edge16S029S004.data0_4 0 2576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S004.holds0_3 1874 2077 (by decide +kernel)) (Block.ok.part Edge16S029S004.holds0_4 0 2576 (by decide +kernel)))

theorem holds24_47 : Block.ok 16 data24_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S004.data0_2 1109 2843) (Block.part Edge16S029S004.data0_3 0 1874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S004.holds0_2 1109 2843 (by decide +kernel)) (Block.ok.part Edge16S029S004.holds0_3 0 1874 (by decide +kernel)))

theorem holds24_46 : Block.ok 16 data24_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S004.data0_1 452 3499) (Block.part Edge16S029S004.data0_2 0 1109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S004.holds0_1 452 3499 (by decide +kernel)) (Block.ok.part Edge16S029S004.holds0_2 0 1109 (by decide +kernel)))

theorem holds24_45 : Block.ok 16 data24_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S004.data0_0 8 3943) (Block.part Edge16S029S004.data0_1 0 452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S004.holds0_0 8 3943 (by decide +kernel)) (Block.ok.part Edge16S029S004.holds0_1 0 452 (by decide +kernel)))

theorem holds24_44 : Block.ok 16 data24_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S003.data0_11 3556 395) (Block.add Edge16S029S003.data0_12 (Block.part Edge16S029S004.data0_0 0 8)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S003.holds0_11 3556 395 (by decide +kernel)) (Block.ok.add Edge16S029S003.holds0_12 (Block.ok.part Edge16S029S004.holds0_0 0 8 (by decide +kernel))))

theorem holds24_43 : Block.ok 16 data24_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S003.data0_10 2924 1027) (Block.part Edge16S029S003.data0_11 0 3556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S003.holds0_10 2924 1027 (by decide +kernel)) (Block.ok.part Edge16S029S003.holds0_11 0 3556 (by decide +kernel)))

theorem holds24_42 : Block.ok 16 data24_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S003.data0_9 2142 1810) (Block.part Edge16S029S003.data0_10 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S003.holds0_9 2142 1810 (by decide +kernel)) (Block.ok.part Edge16S029S003.holds0_10 0 2924 (by decide +kernel)))

theorem holds24_41 : Block.ok 16 data24_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S003.data0_8 1313 2638) (Block.part Edge16S029S003.data0_9 0 2142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S003.holds0_8 1313 2638 (by decide +kernel)) (Block.ok.part Edge16S029S003.holds0_9 0 2142 (by decide +kernel)))

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S003.data0_7 281 3670) (Block.part Edge16S029S003.data0_8 0 1313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S003.holds0_7 281 3670 (by decide +kernel)) (Block.ok.part Edge16S029S003.holds0_8 0 1313 (by decide +kernel)))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S003.data0_5 3199 752) (Block.add Edge16S029S003.data0_6 (Block.part Edge16S029S003.data0_7 0 281)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S003.holds0_5 3199 752 (by decide +kernel)) (Block.ok.add Edge16S029S003.holds0_6 (Block.ok.part Edge16S029S003.holds0_7 0 281 (by decide +kernel))))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S003.data0_4 2253 1698) (Block.part Edge16S029S003.data0_5 0 3199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S003.holds0_4 2253 1698 (by decide +kernel)) (Block.ok.part Edge16S029S003.holds0_5 0 3199 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S003.data0_3 1375 2577) (Block.part Edge16S029S003.data0_4 0 2253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S003.holds0_3 1375 2577 (by decide +kernel)) (Block.ok.part Edge16S029S003.holds0_4 0 2253 (by decide +kernel)))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S003.data0_2 427 3524) (Block.part Edge16S029S003.data0_3 0 1375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S003.holds0_2 427 3524 (by decide +kernel)) (Block.ok.part Edge16S029S003.holds0_3 0 1375 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S003.data0_0 3583 368) (Block.add Edge16S029S003.data0_1 (Block.part Edge16S029S003.data0_2 0 427)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S003.holds0_0 3583 368 (by decide +kernel)) (Block.ok.add Edge16S029S003.holds0_1 (Block.ok.part Edge16S029S003.holds0_2 0 427 (by decide +kernel))))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S002.data0_12 2838 1114) (Block.part Edge16S029S003.data0_0 0 3583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S002.holds0_12 2838 1114 (by decide +kernel)) (Block.ok.part Edge16S029S003.holds0_0 0 3583 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S002.data0_11 1870 2081) (Block.part Edge16S029S002.data0_12 0 2838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S002.holds0_11 1870 2081 (by decide +kernel)) (Block.ok.part Edge16S029S002.holds0_12 0 2838 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S002.data0_10 824 3127) (Block.part Edge16S029S002.data0_11 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S002.holds0_10 824 3127 (by decide +kernel)) (Block.ok.part Edge16S029S002.holds0_11 0 1870 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S002.data0_8 3920 31) (Block.add Edge16S029S002.data0_9 (Block.part Edge16S029S002.data0_10 0 824)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S002.holds0_8 3920 31 (by decide +kernel)) (Block.ok.add Edge16S029S002.holds0_9 (Block.ok.part Edge16S029S002.holds0_10 0 824 (by decide +kernel))))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S002.data0_7 2822 1129) (Block.part Edge16S029S002.data0_8 0 3920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S002.holds0_7 2822 1129 (by decide +kernel)) (Block.ok.part Edge16S029S002.holds0_8 0 3920 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S002.data0_6 1768 2184) (Block.part Edge16S029S002.data0_7 0 2822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S002.holds0_6 1768 2184 (by decide +kernel)) (Block.ok.part Edge16S029S002.holds0_7 0 2822 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S002.data0_5 754 3197) (Block.part Edge16S029S002.data0_6 0 1768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S002.holds0_5 754 3197 (by decide +kernel)) (Block.ok.part Edge16S029S002.holds0_6 0 1768 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S002.data0_3 3751 201) (Block.add Edge16S029S002.data0_4 (Block.part Edge16S029S002.data0_5 0 754)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S002.holds0_3 3751 201 (by decide +kernel)) (Block.ok.add Edge16S029S002.holds0_4 (Block.ok.part Edge16S029S002.holds0_5 0 754 (by decide +kernel))))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S002.data0_2 2741 1210) (Block.part Edge16S029S002.data0_3 0 3751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S002.holds0_2 2741 1210 (by decide +kernel)) (Block.ok.part Edge16S029S002.holds0_3 0 3751 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S002.data0_1 1555 2396) (Block.part Edge16S029S002.data0_2 0 2741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S002.holds0_1 1555 2396 (by decide +kernel)) (Block.ok.part Edge16S029S002.holds0_2 0 2741 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S002.data0_0 370 3581) (Block.part Edge16S029S002.data0_1 0 1555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S002.holds0_0 370 3581 (by decide +kernel)) (Block.ok.part Edge16S029S002.holds0_1 0 1555 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S001.data0_11 3080 871) (Block.add Edge16S029S001.data0_12 (Block.part Edge16S029S002.data0_0 0 370)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S001.holds0_11 3080 871 (by decide +kernel)) (Block.ok.add Edge16S029S001.holds0_12 (Block.ok.part Edge16S029S002.holds0_0 0 370 (by decide +kernel))))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S001.data0_10 2001 1950) (Block.part Edge16S029S001.data0_11 0 3080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S001.holds0_10 2001 1950 (by decide +kernel)) (Block.ok.part Edge16S029S001.holds0_11 0 3080 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S001.data0_9 1106 2846) (Block.part Edge16S029S001.data0_10 0 2001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S001.holds0_9 1106 2846 (by decide +kernel)) (Block.ok.part Edge16S029S001.holds0_10 0 2001 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S001.data0_8 296 3655) (Block.part Edge16S029S001.data0_9 0 1106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S001.holds0_8 296 3655 (by decide +kernel)) (Block.ok.part Edge16S029S001.holds0_9 0 1106 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S001.data0_6 3266 686) (Block.add Edge16S029S001.data0_7 (Block.part Edge16S029S001.data0_8 0 296)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S001.holds0_6 3266 686 (by decide +kernel)) (Block.ok.add Edge16S029S001.holds0_7 (Block.ok.part Edge16S029S001.holds0_8 0 296 (by decide +kernel))))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S001.data0_5 2196 1755) (Block.part Edge16S029S001.data0_6 0 3266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S001.holds0_5 2196 1755 (by decide +kernel)) (Block.ok.part Edge16S029S001.holds0_6 0 3266 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S001.data0_4 1155 2796) (Block.part Edge16S029S001.data0_5 0 2196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S001.holds0_4 1155 2796 (by decide +kernel)) (Block.ok.part Edge16S029S001.holds0_5 0 2196 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S001.data0_3 217 3735) (Block.part Edge16S029S001.data0_4 0 1155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S001.holds0_3 217 3735 (by decide +kernel)) (Block.ok.part Edge16S029S001.holds0_4 0 1155 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S029S001.data0_1 3452 499) (Block.add Edge16S029S001.data0_2 (Block.part Edge16S029S001.data0_3 0 217)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S029S001.holds0_1 3452 499 (by decide +kernel)) (Block.ok.add Edge16S029S001.holds0_2 (Block.ok.part Edge16S029S001.holds0_3 0 217 (by decide +kernel))))
