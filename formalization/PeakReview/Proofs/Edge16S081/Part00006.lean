module

public import PeakReview.Proofs.Edge16S081S000.Part00005
public import PeakReview.Proofs.Edge16S081S001.Part00006
public import PeakReview.Proofs.Edge16S081S002.Part00007
public import PeakReview.Proofs.Edge16S081S003.Part00007
public import PeakReview.Proofs.Edge16S081S004.Part00008
public import PeakReview.Proofs.Edge16S081S005.Part00009
public import PeakReview.Proofs.Edge16S081S006.Part00009
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S081.Data

/-! Terminal root 16. The kernel checks every transition on 168,833 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds25_73 : Block.ok 16 data25_73 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S006.data0_11 1740 1991) Edge16S081S006.data0_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S006.holds0_11 1740 1991 (by decide +kernel)) Edge16S081S006.holds0_12)

theorem holds25_72 : Block.ok 16 data25_72 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S006.data0_10 7 3724) (Block.part Edge16S081S006.data0_11 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S006.holds0_10 7 3724 (by decide +kernel)) (Block.ok.part Edge16S081S006.holds0_11 0 1740 (by decide +kernel)))

theorem holds25_71 : Block.ok 16 data25_71 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S006.data0_8 2072 1660) (Block.add Edge16S081S006.data0_9 (Block.part Edge16S081S006.data0_10 0 7)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S006.holds0_8 2072 1660 (by decide +kernel)) (Block.ok.add Edge16S081S006.holds0_9 (Block.ok.part Edge16S081S006.holds0_10 0 7 (by decide +kernel))))

theorem holds25_70 : Block.ok 16 data25_70 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S006.data0_7 514 3217) (Block.part Edge16S081S006.data0_8 0 2072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S006.holds0_7 514 3217 (by decide +kernel)) (Block.ok.part Edge16S081S006.holds0_8 0 2072 (by decide +kernel)))

theorem holds25_69 : Block.ok 16 data25_69 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S006.data0_5 2762 969) (Block.add Edge16S081S006.data0_6 (Block.part Edge16S081S006.data0_7 0 514)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S006.holds0_5 2762 969 (by decide +kernel)) (Block.ok.add Edge16S081S006.holds0_6 (Block.ok.part Edge16S081S006.holds0_7 0 514 (by decide +kernel))))

theorem holds25_68 : Block.ok 16 data25_68 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S006.data0_4 1240 2492) (Block.part Edge16S081S006.data0_5 0 2762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S006.holds0_4 1240 2492 (by decide +kernel)) (Block.ok.part Edge16S081S006.holds0_5 0 2762 (by decide +kernel)))

theorem holds25_67 : Block.ok 16 data25_67 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S006.data0_2 3507 224) (Block.add Edge16S081S006.data0_3 (Block.part Edge16S081S006.data0_4 0 1240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S006.holds0_2 3507 224 (by decide +kernel)) (Block.ok.add Edge16S081S006.holds0_3 (Block.ok.part Edge16S081S006.holds0_4 0 1240 (by decide +kernel))))

theorem holds25_66 : Block.ok 16 data25_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S006.data0_1 2033 1698) (Block.part Edge16S081S006.data0_2 0 3507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S006.holds0_1 2033 1698 (by decide +kernel)) (Block.ok.part Edge16S081S006.holds0_2 0 3507 (by decide +kernel)))

theorem holds25_65 : Block.ok 16 data25_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S006.data0_0 554 3177) (Block.part Edge16S081S006.data0_1 0 2033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S006.holds0_0 554 3177 (by decide +kernel)) (Block.ok.part Edge16S081S006.holds0_1 0 2033 (by decide +kernel)))

theorem holds25_64 : Block.ok 16 data25_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S005.data0_11 2805 926) (Block.add Edge16S081S005.data0_12 (Block.part Edge16S081S006.data0_0 0 554)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S005.holds0_11 2805 926 (by decide +kernel)) (Block.ok.add Edge16S081S005.holds0_12 (Block.ok.part Edge16S081S006.holds0_0 0 554 (by decide +kernel))))

theorem holds25_63 : Block.ok 16 data25_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S005.data0_10 1340 2391) (Block.part Edge16S081S005.data0_11 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S005.holds0_10 1340 2391 (by decide +kernel)) (Block.ok.part Edge16S081S005.holds0_11 0 2805 (by decide +kernel)))

theorem holds25_62 : Block.ok 16 data25_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S005.data0_8 3520 211) (Block.add Edge16S081S005.data0_9 (Block.part Edge16S081S005.data0_10 0 1340)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S005.holds0_8 3520 211 (by decide +kernel)) (Block.ok.add Edge16S081S005.holds0_9 (Block.ok.part Edge16S081S005.holds0_10 0 1340 (by decide +kernel))))

theorem holds25_61 : Block.ok 16 data25_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S005.data0_7 1907 1824) (Block.part Edge16S081S005.data0_8 0 3520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S005.holds0_7 1907 1824 (by decide +kernel)) (Block.ok.part Edge16S081S005.holds0_8 0 3520 (by decide +kernel)))

theorem holds25_60 : Block.ok 16 data25_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S005.data0_6 345 3387) (Block.part Edge16S081S005.data0_7 0 1907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S005.holds0_6 345 3387 (by decide +kernel)) (Block.ok.part Edge16S081S005.holds0_7 0 1907 (by decide +kernel)))

theorem holds25_59 : Block.ok 16 data25_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S005.data0_4 2519 1212) (Block.add Edge16S081S005.data0_5 (Block.part Edge16S081S005.data0_6 0 345)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S005.holds0_4 2519 1212 (by decide +kernel)) (Block.ok.add Edge16S081S005.holds0_5 (Block.ok.part Edge16S081S005.holds0_6 0 345 (by decide +kernel))))

theorem holds25_58 : Block.ok 16 data25_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S005.data0_3 1141 2590) (Block.part Edge16S081S005.data0_4 0 2519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S005.holds0_3 1141 2590 (by decide +kernel)) (Block.ok.part Edge16S081S005.holds0_4 0 2519 (by decide +kernel)))

theorem holds25_57 : Block.ok 16 data25_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S005.data0_1 3339 392) (Block.add Edge16S081S005.data0_2 (Block.part Edge16S081S005.data0_3 0 1141)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S005.holds0_1 3339 392 (by decide +kernel)) (Block.ok.add Edge16S081S005.holds0_2 (Block.ok.part Edge16S081S005.holds0_3 0 1141 (by decide +kernel))))

theorem holds25_56 : Block.ok 16 data25_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S005.data0_0 1799 1932) (Block.part Edge16S081S005.data0_1 0 3339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S005.holds0_0 1799 1932 (by decide +kernel)) (Block.ok.part Edge16S081S005.holds0_1 0 3339 (by decide +kernel)))

theorem holds25_55 : Block.ok 16 data25_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S004.data0_12 371 3361) (Block.part Edge16S081S005.data0_0 0 1799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S004.holds0_12 371 3361 (by decide +kernel)) (Block.ok.part Edge16S081S005.holds0_0 0 1799 (by decide +kernel)))

theorem holds25_54 : Block.ok 16 data25_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S004.data0_10 2628 1103) (Block.add Edge16S081S004.data0_11 (Block.part Edge16S081S004.data0_12 0 371)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S004.holds0_10 2628 1103 (by decide +kernel)) (Block.ok.add Edge16S081S004.holds0_11 (Block.ok.part Edge16S081S004.holds0_12 0 371 (by decide +kernel))))

theorem holds25_53 : Block.ok 16 data25_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S004.data0_9 1022 2709) (Block.part Edge16S081S004.data0_10 0 2628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S004.holds0_9 1022 2709 (by decide +kernel)) (Block.ok.part Edge16S081S004.holds0_10 0 2628 (by decide +kernel)))

theorem holds25_52 : Block.ok 16 data25_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S004.data0_7 3403 328) (Block.add Edge16S081S004.data0_8 (Block.part Edge16S081S004.data0_9 0 1022)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S004.holds0_7 3403 328 (by decide +kernel)) (Block.ok.add Edge16S081S004.holds0_8 (Block.ok.part Edge16S081S004.holds0_9 0 1022 (by decide +kernel))))

theorem holds25_51 : Block.ok 16 data25_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S004.data0_6 1958 1774) (Block.part Edge16S081S004.data0_7 0 3403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S004.holds0_6 1958 1774 (by decide +kernel)) (Block.ok.part Edge16S081S004.holds0_7 0 3403 (by decide +kernel)))

theorem holds25_50 : Block.ok 16 data25_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S004.data0_5 621 3110) (Block.part Edge16S081S004.data0_6 0 1958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S004.holds0_5 621 3110 (by decide +kernel)) (Block.ok.part Edge16S081S004.holds0_6 0 1958 (by decide +kernel)))

theorem holds25_49 : Block.ok 16 data25_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S004.data0_3 3090 641) (Block.add Edge16S081S004.data0_4 (Block.part Edge16S081S004.data0_5 0 621)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S004.holds0_3 3090 641 (by decide +kernel)) (Block.ok.add Edge16S081S004.holds0_4 (Block.ok.part Edge16S081S004.holds0_5 0 621 (by decide +kernel))))

theorem holds25_48 : Block.ok 16 data25_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S004.data0_2 1825 1906) (Block.part Edge16S081S004.data0_3 0 3090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S004.holds0_2 1825 1906 (by decide +kernel)) (Block.ok.part Edge16S081S004.holds0_3 0 3090 (by decide +kernel)))

theorem holds25_47 : Block.ok 16 data25_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S004.data0_1 588 3143) (Block.part Edge16S081S004.data0_2 0 1825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S004.holds0_1 588 3143 (by decide +kernel)) (Block.ok.part Edge16S081S004.holds0_2 0 1825 (by decide +kernel)))

theorem holds25_46 : Block.ok 16 data25_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S003.data0_12 3146 586) (Block.add Edge16S081S004.data0_0 (Block.part Edge16S081S004.data0_1 0 588)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S003.holds0_12 3146 586 (by decide +kernel)) (Block.ok.add Edge16S081S004.holds0_0 (Block.ok.part Edge16S081S004.holds0_1 0 588 (by decide +kernel))))

theorem holds25_45 : Block.ok 16 data25_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S003.data0_11 1856 1875) (Block.part Edge16S081S003.data0_12 0 3146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S003.holds0_11 1856 1875 (by decide +kernel)) (Block.ok.part Edge16S081S003.holds0_12 0 3146 (by decide +kernel)))

theorem holds25_44 : Block.ok 16 data25_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S003.data0_10 581 3150) (Block.part Edge16S081S003.data0_11 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S003.holds0_10 581 3150 (by decide +kernel)) (Block.ok.part Edge16S081S003.holds0_11 0 1856 (by decide +kernel)))

theorem holds25_43 : Block.ok 16 data25_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S003.data0_8 3007 724) (Block.add Edge16S081S003.data0_9 (Block.part Edge16S081S003.data0_10 0 581)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S003.holds0_8 3007 724 (by decide +kernel)) (Block.ok.add Edge16S081S003.holds0_9 (Block.ok.part Edge16S081S003.holds0_10 0 581 (by decide +kernel))))

theorem holds25_42 : Block.ok 16 data25_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S003.data0_7 1808 1923) (Block.part Edge16S081S003.data0_8 0 3007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S003.holds0_7 1808 1923 (by decide +kernel)) (Block.ok.part Edge16S081S003.holds0_8 0 3007 (by decide +kernel)))

theorem holds25_41 : Block.ok 16 data25_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S003.data0_6 652 3080) (Block.part Edge16S081S003.data0_7 0 1808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S003.holds0_6 652 3080 (by decide +kernel)) (Block.ok.part Edge16S081S003.holds0_7 0 1808 (by decide +kernel)))

theorem holds25_40 : Block.ok 16 data25_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S003.data0_4 3407 324) (Block.add Edge16S081S003.data0_5 (Block.part Edge16S081S003.data0_6 0 652)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S003.holds0_4 3407 324 (by decide +kernel)) (Block.ok.add Edge16S081S003.holds0_5 (Block.ok.part Edge16S081S003.holds0_6 0 652 (by decide +kernel))))

theorem holds25_39 : Block.ok 16 data25_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S003.data0_3 2566 1165) (Block.part Edge16S081S003.data0_4 0 3407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S003.holds0_3 2566 1165 (by decide +kernel)) (Block.ok.part Edge16S081S003.holds0_4 0 3407 (by decide +kernel)))

theorem holds25_38 : Block.ok 16 data25_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S003.data0_2 1740 1991) (Block.part Edge16S081S003.data0_3 0 2566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S003.holds0_2 1740 1991 (by decide +kernel)) (Block.ok.part Edge16S081S003.holds0_3 0 2566 (by decide +kernel)))

theorem holds25_37 : Block.ok 16 data25_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S003.data0_1 730 3001) (Block.part Edge16S081S003.data0_2 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S003.holds0_1 730 3001 (by decide +kernel)) (Block.ok.part Edge16S081S003.holds0_2 0 1740 (by decide +kernel)))

theorem holds25_36 : Block.ok 16 data25_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S002.data0_12 3421 311) (Block.add Edge16S081S003.data0_0 (Block.part Edge16S081S003.data0_1 0 730)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S002.holds0_12 3421 311 (by decide +kernel)) (Block.ok.add Edge16S081S003.holds0_0 (Block.ok.part Edge16S081S003.holds0_1 0 730 (by decide +kernel))))

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S002.data0_11 2427 1304) (Block.part Edge16S081S002.data0_12 0 3421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S002.holds0_11 2427 1304 (by decide +kernel)) (Block.ok.part Edge16S081S002.holds0_12 0 3421 (by decide +kernel)))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S002.data0_10 1422 2309) (Block.part Edge16S081S002.data0_11 0 2427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S002.holds0_10 1422 2309 (by decide +kernel)) (Block.ok.part Edge16S081S002.holds0_11 0 2427 (by decide +kernel)))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S002.data0_9 357 3374) (Block.part Edge16S081S002.data0_10 0 1422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S002.holds0_9 357 3374 (by decide +kernel)) (Block.ok.part Edge16S081S002.holds0_10 0 1422 (by decide +kernel)))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S081S002.data0_7 3039 692) (Block.add Edge16S081S002.data0_8 (Block.part Edge16S081S002.data0_9 0 357)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S081S002.holds0_7 3039 692 (by decide +kernel)) (Block.ok.add Edge16S081S002.holds0_8 (Block.ok.part Edge16S081S002.holds0_9 0 357 (by decide +kernel))))
