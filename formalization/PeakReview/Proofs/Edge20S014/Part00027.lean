module

public import PeakReview.Proofs.Edge20S014.Part00020

/-! Terminal root 20. The kernel checks every transition on 167,543 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_34 : Block.ok 20 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_33 1285 2708) (Block.part data18_34 0 1048))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 1285 2708 (by decide +kernel)) (Block.ok.part holds18_34 0 1048 (by decide +kernel)))

theorem holds17_33 : Block.ok 20 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_32 1405 2588) (Block.part data18_33 0 1285))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 1405 2588 (by decide +kernel)) (Block.ok.part holds18_33 0 1285 (by decide +kernel)))

theorem holds17_32 : Block.ok 20 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_31 1490 2503) (Block.part data18_32 0 1405))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 1490 2503 (by decide +kernel)) (Block.ok.part holds18_32 0 1405 (by decide +kernel)))

theorem holds17_31 : Block.ok 20 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_30 1651 2343) (Block.part data18_31 0 1490))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 1651 2343 (by decide +kernel)) (Block.ok.part holds18_31 0 1490 (by decide +kernel)))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_29 1837 2156) (Block.part data18_30 0 1651))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1837 2156 (by decide +kernel)) (Block.ok.part holds18_30 0 1651 (by decide +kernel)))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_28 2162 1831) (Block.part data18_29 0 1837))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 2162 1831 (by decide +kernel)) (Block.ok.part holds18_29 0 1837 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_27 2488 1505) (Block.part data18_28 0 2162))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 2488 1505 (by decide +kernel)) (Block.ok.part holds18_28 0 2162 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_26 2719 1274) (Block.part data18_27 0 2488))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2719 1274 (by decide +kernel)) (Block.ok.part holds18_27 0 2488 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_25 2878 1115) (Block.part data18_26 0 2719))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 2878 1115 (by decide +kernel)) (Block.ok.part holds18_26 0 2719 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_24 3201 793) (Block.part data18_25 0 2878))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3201 793 (by decide +kernel)) (Block.ok.part holds18_25 0 2878 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_23 3491 502) (Block.part data18_24 0 3201))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3491 502 (by decide +kernel)) (Block.ok.part holds18_24 0 3201 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_22 3614 379) (Block.part data18_23 0 3491))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 3614 379 (by decide +kernel)) (Block.ok.part holds18_23 0 3491 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_21 3705 288) (Block.part data18_22 0 3614))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 3705 288 (by decide +kernel)) (Block.ok.part holds18_22 0 3614 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_20 3960 33) (Block.part data18_21 0 3705))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 3960 33 (by decide +kernel)) (Block.ok.part holds18_21 0 3705 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.part data18_20 38 3922)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_20 38 3922 (by decide +kernel))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_19 11 3982) (Block.part data18_20 0 38))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 11 3982 (by decide +kernel)) (Block.ok.part holds18_20 0 38 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_17 3846 147) (Block.add data18_18 (Block.part data18_19 0 11)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 3846 147 (by decide +kernel)) (Block.ok.add holds18_18 (Block.ok.part holds18_19 0 11 (by decide +kernel))))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_16 3619 374) (Block.part data18_17 0 3846))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3619 374 (by decide +kernel)) (Block.ok.part holds18_17 0 3846 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_15 3437 556) (Block.part data18_16 0 3619))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3437 556 (by decide +kernel)) (Block.ok.part holds18_16 0 3619 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_14 3248 745) (Block.part data18_15 0 3437))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3248 745 (by decide +kernel)) (Block.ok.part holds18_15 0 3437 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_13 3188 805) (Block.part data18_14 0 3248))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3188 805 (by decide +kernel)) (Block.ok.part holds18_14 0 3248 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_12 3113 881) (Block.part data18_13 0 3188))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3113 881 (by decide +kernel)) (Block.ok.part holds18_13 0 3188 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_11 3016 977) (Block.part data18_12 0 3113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3016 977 (by decide +kernel)) (Block.ok.part holds18_12 0 3113 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_10 2940 1053) (Block.part data18_11 0 3016))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2940 1053 (by decide +kernel)) (Block.ok.part holds18_11 0 3016 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_9 2862 1131) (Block.part data18_10 0 2940))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2862 1131 (by decide +kernel)) (Block.ok.part holds18_10 0 2940 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_8 2806 1187) (Block.part data18_9 0 2862))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2806 1187 (by decide +kernel)) (Block.ok.part holds18_9 0 2862 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 2696 1297) (Block.part data18_8 0 2806))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2696 1297 (by decide +kernel)) (Block.ok.part holds18_8 0 2806 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 2734 1260) (Block.part data18_7 0 2696))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 2734 1260 (by decide +kernel)) (Block.ok.part holds18_7 0 2696 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 2753 1240) (Block.part data18_6 0 2734))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2753 1240 (by decide +kernel)) (Block.ok.part holds18_6 0 2734 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 2746 1247) (Block.part data18_5 0 2753))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2746 1247 (by decide +kernel)) (Block.ok.part holds18_5 0 2753 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 2948 1045) (Block.part data18_4 0 2746))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2948 1045 (by decide +kernel)) (Block.ok.part holds18_4 0 2746 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 3153 840) (Block.part data18_3 0 2948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3153 840 (by decide +kernel)) (Block.ok.part holds18_3 0 2948 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 3463 530) (Block.part data18_2 0 3153))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3463 530 (by decide +kernel)) (Block.ok.part holds18_2 0 3153 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3630 363) (Block.part data18_1 0 3463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3630 363 (by decide +kernel)) (Block.ok.part holds18_1 0 3463 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3630)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3630 (by decide +kernel))

theorem holds16_72 : Block.ok 20 data16_72 :=
  Block.pass (b := (Block.add (Block.part data17_79 3397 589) data17_80)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_79 3397 589 (by decide +kernel)) holds17_80)

theorem holds16_71 : Block.ok 20 data16_71 :=
  Block.pass (b := (Block.add (Block.part data17_78 2957 1029) (Block.part data17_79 0 3397))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_78 2957 1029 (by decide +kernel)) (Block.ok.part holds17_79 0 3397 (by decide +kernel)))

theorem holds16_70 : Block.ok 20 data16_70 :=
  Block.pass (b := (Block.add (Block.part data17_77 2407 1579) (Block.part data17_78 0 2957))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_77 2407 1579 (by decide +kernel)) (Block.ok.part holds17_78 0 2957 (by decide +kernel)))

theorem holds16_69 : Block.ok 20 data16_69 :=
  Block.pass (b := (Block.add (Block.part data17_76 1908 2078) (Block.part data17_77 0 2407))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_76 1908 2078 (by decide +kernel)) (Block.ok.part holds17_77 0 2407 (by decide +kernel)))

theorem holds16_68 : Block.ok 20 data16_68 :=
  Block.pass (b := (Block.add (Block.part data17_75 1460 2526) (Block.part data17_76 0 1908))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_75 1460 2526 (by decide +kernel)) (Block.ok.part holds17_76 0 1908 (by decide +kernel)))

theorem holds16_67 : Block.ok 20 data16_67 :=
  Block.pass (b := (Block.add (Block.part data17_74 949 3038) (Block.part data17_75 0 1460))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_74 949 3038 (by decide +kernel)) (Block.ok.part holds17_75 0 1460 (by decide +kernel)))

theorem holds16_66 : Block.ok 20 data16_66 :=
  Block.pass (b := (Block.add (Block.part data17_73 525 3461) (Block.part data17_74 0 949))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_73 525 3461 (by decide +kernel)) (Block.ok.part holds17_74 0 949 (by decide +kernel)))
