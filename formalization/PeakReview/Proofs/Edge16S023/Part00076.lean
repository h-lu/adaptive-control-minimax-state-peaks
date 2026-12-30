module

public import PeakReview.Proofs.Edge16S023.Part00069

/-! Terminal root 16. The kernel checks every transition on 166,327 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_46 3111 892) (Block.add data18_47 (Block.part data18_48 0 511)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 3111 892 (by decide +kernel)) (Block.ok.add holds18_47 (Block.ok.part holds18_48 0 511 (by decide +kernel))))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_45 1836 2168) (Block.part data18_46 0 3111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 1836 2168 (by decide +kernel)) (Block.ok.part holds18_46 0 3111 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_44 514 3489) (Block.part data18_45 0 1836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 514 3489 (by decide +kernel)) (Block.ok.part holds18_45 0 1836 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_42 3150 853) (Block.add data18_43 (Block.part data18_44 0 514)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 3150 853 (by decide +kernel)) (Block.ok.add holds18_43 (Block.ok.part holds18_44 0 514 (by decide +kernel))))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_41 1819 2185) (Block.part data18_42 0 3150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 1819 2185 (by decide +kernel)) (Block.ok.part holds18_42 0 3150 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_40 460 3543) (Block.part data18_41 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 460 3543 (by decide +kernel)) (Block.ok.part holds18_41 0 1819 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_38 3297 706) (Block.add data18_39 (Block.part data18_40 0 460)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 3297 706 (by decide +kernel)) (Block.ok.add holds18_39 (Block.ok.part holds18_40 0 460 (by decide +kernel))))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_37 2049 1955) (Block.part data18_38 0 3297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 2049 1955 (by decide +kernel)) (Block.ok.part holds18_38 0 3297 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_36 766 3237) (Block.part data18_37 0 2049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 766 3237 (by decide +kernel)) (Block.ok.part holds18_37 0 2049 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_34 3584 419) (Block.add data18_35 (Block.part data18_36 0 766)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 3584 419 (by decide +kernel)) (Block.ok.add holds18_35 (Block.ok.part holds18_36 0 766 (by decide +kernel))))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_33 2327 1677) (Block.part data18_34 0 3584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 2327 1677 (by decide +kernel)) (Block.ok.part holds18_34 0 3584 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_32 1251 2752) (Block.part data18_33 0 2327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 1251 2752 (by decide +kernel)) (Block.ok.part holds18_33 0 2327 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_31 107 3897) (Block.part data18_32 0 1251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 107 3897 (by decide +kernel)) (Block.ok.part holds18_32 0 1251 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_29 2993 1011) (Block.add data18_30 (Block.part data18_31 0 107)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 2993 1011 (by decide +kernel)) (Block.ok.add holds18_30 (Block.ok.part holds18_31 0 107 (by decide +kernel))))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_28 1872 2131) (Block.part data18_29 0 2993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 1872 2131 (by decide +kernel)) (Block.ok.part holds18_29 0 2993 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_27 752 3252) (Block.part data18_28 0 1872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 752 3252 (by decide +kernel)) (Block.ok.part holds18_28 0 1872 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_25 3538 466) (Block.add data18_26 (Block.part data18_27 0 752)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 3538 466 (by decide +kernel)) (Block.ok.add holds18_26 (Block.ok.part holds18_27 0 752 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_24 2430 1573) (Block.part data18_25 0 3538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 2430 1573 (by decide +kernel)) (Block.ok.part holds18_25 0 3538 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 1311 2693) (Block.part data18_24 0 2430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1311 2693 (by decide +kernel)) (Block.ok.part holds18_24 0 2430 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 183 3820) (Block.part data18_23 0 1311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 183 3820 (by decide +kernel)) (Block.ok.part holds18_23 0 1311 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_20 3188 815) (Block.add data18_21 (Block.part data18_22 0 183)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 3188 815 (by decide +kernel)) (Block.ok.add holds18_21 (Block.ok.part holds18_22 0 183 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_19 2184 1820) (Block.part data18_20 0 3188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 2184 1820 (by decide +kernel)) (Block.ok.part holds18_20 0 3188 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 1273 2730) (Block.part data18_19 0 2184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1273 2730 (by decide +kernel)) (Block.ok.part holds18_19 0 2184 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 216 3788) (Block.part data18_18 0 1273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 216 3788 (by decide +kernel)) (Block.ok.part holds18_18 0 1273 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_15 3257 747) (Block.add data18_16 (Block.part data18_17 0 216)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3257 747 (by decide +kernel)) (Block.ok.add holds18_16 (Block.ok.part holds18_17 0 216 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 2445 1558) (Block.part data18_15 0 3257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2445 1558 (by decide +kernel)) (Block.ok.part holds18_15 0 3257 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 1617 2387) (Block.part data18_14 0 2445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1617 2387 (by decide +kernel)) (Block.ok.part holds18_14 0 2445 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 720 3283) (Block.part data18_13 0 1617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 720 3283 (by decide +kernel)) (Block.ok.part holds18_13 0 1617 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 3829 174) (Block.add data18_11 (Block.part data18_12 0 720)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 3829 174 (by decide +kernel)) (Block.ok.add holds18_11 (Block.ok.part holds18_12 0 720 (by decide +kernel))))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 2889 1115) (Block.part data18_10 0 3829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2889 1115 (by decide +kernel)) (Block.ok.part holds18_10 0 3829 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 2183 1820) (Block.part data18_9 0 2889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2183 1820 (by decide +kernel)) (Block.ok.part holds18_9 0 2889 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 1427 2577) (Block.part data18_8 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1427 2577 (by decide +kernel)) (Block.ok.part holds18_8 0 2183 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 733 3270) (Block.part data18_7 0 1427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 733 3270 (by decide +kernel)) (Block.ok.part holds18_7 0 1427 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 21 3983) (Block.part data18_6 0 733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 21 3983 (by decide +kernel)) (Block.ok.part holds18_6 0 733 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3064 940) (Block.add data18_4 (Block.part data18_5 0 21)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3064 940 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 21 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2085 1918) (Block.part data18_3 0 3064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2085 1918 (by decide +kernel)) (Block.ok.part holds18_3 0 3064 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1130 2874) (Block.part data18_2 0 2085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1130 2874 (by decide +kernel)) (Block.ok.part holds18_2 0 2085 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1130 (by decide +kernel)))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_41 2546 1418) data17_42)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 2546 1418 (by decide +kernel)) holds17_42)

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_40 1097 2867) (Block.part data17_41 0 2546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 1097 2867 (by decide +kernel)) (Block.ok.part holds17_41 0 2546 (by decide +kernel)))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_38 3529 435) (Block.add data17_39 (Block.part data17_40 0 1097)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 3529 435 (by decide +kernel)) (Block.ok.add holds17_39 (Block.ok.part holds17_40 0 1097 (by decide +kernel))))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_37 1927 2038) (Block.part data17_38 0 3529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 1927 2038 (by decide +kernel)) (Block.ok.part holds17_38 0 3529 (by decide +kernel)))
