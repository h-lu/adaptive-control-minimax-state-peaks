module

public import PeakReview.Proofs.Edge16S106S000.Part00005
public import PeakReview.Proofs.Edge16S106S001.Part00007
public import PeakReview.Proofs.Edge16S106S002.Part00008
public import PeakReview.Proofs.Edge16S106S003.Part00009
public import PeakReview.Proofs.Edge16S106S004.Part00009
public import PeakReview.Proofs.Edge16S106S005.Part00011
public import PeakReview.Proofs.Edge16S106S006.Part00012
public import PeakReview.Proofs.Edge16S106S007.Part00013
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S106.Data

/-! Terminal root 16. The kernel checks every transition on 168,992 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds25_82 : Block.ok 16 data25_82 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S007.data0_11 1934 1895) Edge16S106S007.data0_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S007.holds0_11 1934 1895 (by decide +kernel)) Edge16S106S007.holds0_12)

theorem holds25_81 : Block.ok 16 data25_81 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S007.data0_10 127 3703) (Block.part Edge16S106S007.data0_11 0 1934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S007.holds0_10 127 3703 (by decide +kernel)) (Block.ok.part Edge16S106S007.holds0_11 0 1934 (by decide +kernel)))

theorem holds25_80 : Block.ok 16 data25_80 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S007.data0_8 2172 1657) (Block.add Edge16S106S007.data0_9 (Block.part Edge16S106S007.data0_10 0 127)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S007.holds0_8 2172 1657 (by decide +kernel)) (Block.ok.add Edge16S106S007.holds0_9 (Block.ok.part Edge16S106S007.holds0_10 0 127 (by decide +kernel))))

theorem holds25_79 : Block.ok 16 data25_79 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S007.data0_7 573 3257) (Block.part Edge16S106S007.data0_8 0 2172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S007.holds0_7 573 3257 (by decide +kernel)) (Block.ok.part Edge16S106S007.holds0_8 0 2172 (by decide +kernel)))

theorem holds25_78 : Block.ok 16 data25_78 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S007.data0_5 2700 1130) (Block.add Edge16S106S007.data0_6 (Block.part Edge16S106S007.data0_7 0 573)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S007.holds0_5 2700 1130 (by decide +kernel)) (Block.ok.add Edge16S106S007.holds0_6 (Block.ok.part Edge16S106S007.holds0_7 0 573 (by decide +kernel))))

theorem holds25_77 : Block.ok 16 data25_77 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S007.data0_4 917 2912) (Block.part Edge16S106S007.data0_5 0 2700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S007.holds0_4 917 2912 (by decide +kernel)) (Block.ok.part Edge16S106S007.holds0_5 0 2700 (by decide +kernel)))

theorem holds25_76 : Block.ok 16 data25_76 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S007.data0_2 3092 738) (Block.add Edge16S106S007.data0_3 (Block.part Edge16S106S007.data0_4 0 917)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S007.holds0_2 3092 738 (by decide +kernel)) (Block.ok.add Edge16S106S007.holds0_3 (Block.ok.part Edge16S106S007.holds0_4 0 917 (by decide +kernel))))

theorem holds25_75 : Block.ok 16 data25_75 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S007.data0_1 1434 2395) (Block.part Edge16S106S007.data0_2 0 3092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S007.holds0_1 1434 2395 (by decide +kernel)) (Block.ok.part Edge16S106S007.holds0_2 0 3092 (by decide +kernel)))

theorem holds25_74 : Block.ok 16 data25_74 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S006.data0_12 3626 204) (Block.add Edge16S106S007.data0_0 (Block.part Edge16S106S007.data0_1 0 1434)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S006.holds0_12 3626 204 (by decide +kernel)) (Block.ok.add Edge16S106S007.holds0_0 (Block.ok.part Edge16S106S007.holds0_1 0 1434 (by decide +kernel))))

theorem holds25_73 : Block.ok 16 data25_73 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S006.data0_11 1899 1930) (Block.part Edge16S106S006.data0_12 0 3626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S006.holds0_11 1899 1930 (by decide +kernel)) (Block.ok.part Edge16S106S006.holds0_12 0 3626 (by decide +kernel)))

theorem holds25_72 : Block.ok 16 data25_72 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S006.data0_10 187 3642) (Block.part Edge16S106S006.data0_11 0 1899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S006.holds0_10 187 3642 (by decide +kernel)) (Block.ok.part Edge16S106S006.holds0_11 0 1899 (by decide +kernel)))

theorem holds25_71 : Block.ok 16 data25_71 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S006.data0_8 2146 1683) (Block.add Edge16S106S006.data0_9 (Block.part Edge16S106S006.data0_10 0 187)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S006.holds0_8 2146 1683 (by decide +kernel)) (Block.ok.add Edge16S106S006.holds0_9 (Block.ok.part Edge16S106S006.holds0_10 0 187 (by decide +kernel))))

theorem holds25_70 : Block.ok 16 data25_70 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S006.data0_7 420 3409) (Block.part Edge16S106S006.data0_8 0 2146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S006.holds0_7 420 3409 (by decide +kernel)) (Block.ok.part Edge16S106S006.holds0_8 0 2146 (by decide +kernel)))

theorem holds25_69 : Block.ok 16 data25_69 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S006.data0_5 2661 1168) (Block.add Edge16S106S006.data0_6 (Block.part Edge16S106S006.data0_7 0 420)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S006.holds0_5 2661 1168 (by decide +kernel)) (Block.ok.add Edge16S106S006.holds0_6 (Block.ok.part Edge16S106S006.holds0_7 0 420 (by decide +kernel))))

theorem holds25_68 : Block.ok 16 data25_68 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S006.data0_4 980 2849) (Block.part Edge16S106S006.data0_5 0 2661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S006.holds0_4 980 2849 (by decide +kernel)) (Block.ok.part Edge16S106S006.holds0_5 0 2661 (by decide +kernel)))

theorem holds25_67 : Block.ok 16 data25_67 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S006.data0_2 3283 546) (Block.add Edge16S106S006.data0_3 (Block.part Edge16S106S006.data0_4 0 980)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S006.holds0_2 3283 546 (by decide +kernel)) (Block.ok.add Edge16S106S006.holds0_3 (Block.ok.part Edge16S106S006.holds0_4 0 980 (by decide +kernel))))

theorem holds25_66 : Block.ok 16 data25_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S006.data0_1 1725 2104) (Block.part Edge16S106S006.data0_2 0 3283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S006.holds0_1 1725 2104 (by decide +kernel)) (Block.ok.part Edge16S106S006.holds0_2 0 3283 (by decide +kernel)))

theorem holds25_65 : Block.ok 16 data25_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S006.data0_0 139 3690) (Block.part Edge16S106S006.data0_1 0 1725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S006.holds0_0 139 3690 (by decide +kernel)) (Block.ok.part Edge16S106S006.holds0_1 0 1725 (by decide +kernel)))

theorem holds25_64 : Block.ok 16 data25_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S005.data0_11 2546 1283) (Block.add Edge16S106S005.data0_12 (Block.part Edge16S106S006.data0_0 0 139)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S005.holds0_11 2546 1283 (by decide +kernel)) (Block.ok.add Edge16S106S005.holds0_12 (Block.ok.part Edge16S106S006.holds0_0 0 139 (by decide +kernel))))

theorem holds25_63 : Block.ok 16 data25_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S005.data0_10 948 2881) (Block.part Edge16S106S005.data0_11 0 2546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S005.holds0_10 948 2881 (by decide +kernel)) (Block.ok.part Edge16S106S005.holds0_11 0 2546 (by decide +kernel)))

theorem holds25_62 : Block.ok 16 data25_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S005.data0_8 3212 617) (Block.add Edge16S106S005.data0_9 (Block.part Edge16S106S005.data0_10 0 948)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S005.holds0_8 3212 617 (by decide +kernel)) (Block.ok.add Edge16S106S005.holds0_9 (Block.ok.part Edge16S106S005.holds0_10 0 948 (by decide +kernel))))

theorem holds25_61 : Block.ok 16 data25_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S005.data0_7 1804 2025) (Block.part Edge16S106S005.data0_8 0 3212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S005.holds0_7 1804 2025 (by decide +kernel)) (Block.ok.part Edge16S106S005.holds0_8 0 3212 (by decide +kernel)))

theorem holds25_60 : Block.ok 16 data25_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S005.data0_6 416 3414) (Block.part Edge16S106S005.data0_7 0 1804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S005.holds0_6 416 3414 (by decide +kernel)) (Block.ok.part Edge16S106S005.holds0_7 0 1804 (by decide +kernel)))

theorem holds25_59 : Block.ok 16 data25_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S005.data0_4 2669 1160) (Block.add Edge16S106S005.data0_5 (Block.part Edge16S106S005.data0_6 0 416)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S005.holds0_4 2669 1160 (by decide +kernel)) (Block.ok.add Edge16S106S005.holds0_5 (Block.ok.part Edge16S106S005.holds0_6 0 416 (by decide +kernel))))

theorem holds25_58 : Block.ok 16 data25_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S005.data0_3 1260 2570) (Block.part Edge16S106S005.data0_4 0 2669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S005.holds0_3 1260 2570 (by decide +kernel)) (Block.ok.part Edge16S106S005.holds0_4 0 2669 (by decide +kernel)))

theorem holds25_57 : Block.ok 16 data25_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S005.data0_1 3666 163) (Block.add Edge16S106S005.data0_2 (Block.part Edge16S106S005.data0_3 0 1260)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S005.holds0_1 3666 163 (by decide +kernel)) (Block.ok.add Edge16S106S005.holds0_2 (Block.ok.part Edge16S106S005.holds0_3 0 1260 (by decide +kernel))))

theorem holds25_56 : Block.ok 16 data25_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S005.data0_0 2295 1534) (Block.part Edge16S106S005.data0_1 0 3666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S005.holds0_0 2295 1534 (by decide +kernel)) (Block.ok.part Edge16S106S005.holds0_1 0 3666 (by decide +kernel)))

theorem holds25_55 : Block.ok 16 data25_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S004.data0_12 908 2922) (Block.part Edge16S106S005.data0_0 0 2295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S004.holds0_12 908 2922 (by decide +kernel)) (Block.ok.part Edge16S106S005.holds0_0 0 2295 (by decide +kernel)))

theorem holds25_54 : Block.ok 16 data25_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S004.data0_10 3543 286) (Block.add Edge16S106S004.data0_11 (Block.part Edge16S106S004.data0_12 0 908)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S004.holds0_10 3543 286 (by decide +kernel)) (Block.ok.add Edge16S106S004.holds0_11 (Block.ok.part Edge16S106S004.holds0_12 0 908 (by decide +kernel))))

theorem holds25_53 : Block.ok 16 data25_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S004.data0_9 2434 1396) (Block.part Edge16S106S004.data0_10 0 3543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S004.holds0_9 2434 1396 (by decide +kernel)) (Block.ok.part Edge16S106S004.holds0_10 0 3543 (by decide +kernel)))

theorem holds25_52 : Block.ok 16 data25_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S004.data0_8 1346 2483) (Block.part Edge16S106S004.data0_9 0 2434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S004.holds0_8 1346 2483 (by decide +kernel)) (Block.ok.part Edge16S106S004.holds0_9 0 2434 (by decide +kernel)))

theorem holds25_51 : Block.ok 16 data25_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S004.data0_7 375 3454) (Block.part Edge16S106S004.data0_8 0 1346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S004.holds0_7 375 3454 (by decide +kernel)) (Block.ok.part Edge16S106S004.holds0_8 0 1346 (by decide +kernel)))

theorem holds25_50 : Block.ok 16 data25_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S004.data0_5 3175 654) (Block.add Edge16S106S004.data0_6 (Block.part Edge16S106S004.data0_7 0 375)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S004.holds0_5 3175 654 (by decide +kernel)) (Block.ok.add Edge16S106S004.holds0_6 (Block.ok.part Edge16S106S004.holds0_7 0 375 (by decide +kernel))))

theorem holds25_49 : Block.ok 16 data25_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S004.data0_4 2030 1799) (Block.part Edge16S106S004.data0_5 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S004.holds0_4 2030 1799 (by decide +kernel)) (Block.ok.part Edge16S106S004.holds0_5 0 3175 (by decide +kernel)))

theorem holds25_48 : Block.ok 16 data25_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S004.data0_3 958 2872) (Block.part Edge16S106S004.data0_4 0 2030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S004.holds0_3 958 2872 (by decide +kernel)) (Block.ok.part Edge16S106S004.holds0_4 0 2030 (by decide +kernel)))

theorem holds25_47 : Block.ok 16 data25_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S004.data0_1 3743 86) (Block.add Edge16S106S004.data0_2 (Block.part Edge16S106S004.data0_3 0 958)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S004.holds0_1 3743 86 (by decide +kernel)) (Block.ok.add Edge16S106S004.holds0_2 (Block.ok.part Edge16S106S004.holds0_3 0 958 (by decide +kernel))))

theorem holds25_46 : Block.ok 16 data25_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S004.data0_0 2653 1176) (Block.part Edge16S106S004.data0_1 0 3743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S004.holds0_0 2653 1176 (by decide +kernel)) (Block.ok.part Edge16S106S004.holds0_1 0 3743 (by decide +kernel)))

theorem holds25_45 : Block.ok 16 data25_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S003.data0_12 1450 2380) (Block.part Edge16S106S004.data0_0 0 2653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S003.holds0_12 1450 2380 (by decide +kernel)) (Block.ok.part Edge16S106S004.holds0_0 0 2653 (by decide +kernel)))

theorem holds25_44 : Block.ok 16 data25_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S003.data0_11 172 3657) (Block.part Edge16S106S003.data0_12 0 1450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S003.holds0_11 172 3657 (by decide +kernel)) (Block.ok.part Edge16S106S003.holds0_12 0 1450 (by decide +kernel)))

theorem holds25_43 : Block.ok 16 data25_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S003.data0_9 2900 929) (Block.add Edge16S106S003.data0_10 (Block.part Edge16S106S003.data0_11 0 172)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S003.holds0_9 2900 929 (by decide +kernel)) (Block.ok.add Edge16S106S003.holds0_10 (Block.ok.part Edge16S106S003.holds0_11 0 172 (by decide +kernel))))

theorem holds25_42 : Block.ok 16 data25_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S003.data0_8 1814 2015) (Block.part Edge16S106S003.data0_9 0 2900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S003.holds0_8 1814 2015 (by decide +kernel)) (Block.ok.part Edge16S106S003.holds0_9 0 2900 (by decide +kernel)))

theorem holds25_41 : Block.ok 16 data25_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S003.data0_7 720 3110) (Block.part Edge16S106S003.data0_8 0 1814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S003.holds0_7 720 3110 (by decide +kernel)) (Block.ok.part Edge16S106S003.holds0_8 0 1814 (by decide +kernel)))
