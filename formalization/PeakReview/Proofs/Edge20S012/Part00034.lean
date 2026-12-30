module

public import PeakReview.Proofs.Edge20S012.Part00027

/-! Terminal root 20. The kernel checks every transition on 167,904 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 462 3474) (Block.part data18_7 0 178))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 462 3474 (by decide +kernel)) (Block.ok.part holds18_7 0 178 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 754 3182) (Block.part data18_6 0 462))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 754 3182 (by decide +kernel)) (Block.ok.part holds18_6 0 462 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 1180 2756) (Block.part data18_5 0 754))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1180 2756 (by decide +kernel)) (Block.ok.part holds18_5 0 754 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 1558 2378) (Block.part data18_4 0 1180))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1558 2378 (by decide +kernel)) (Block.ok.part holds18_4 0 1180 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 1943 1993) (Block.part data18_3 0 1558))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1943 1993 (by decide +kernel)) (Block.ok.part holds18_3 0 1558 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2484 1452) (Block.part data18_2 0 1943))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2484 1452 (by decide +kernel)) (Block.ok.part holds18_2 0 1943 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2997 938) (Block.part data18_1 0 2484))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2997 938 (by decide +kernel)) (Block.ok.part holds18_1 0 2484 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 2997)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 2997 (by decide +kernel))

theorem holds16_39 : Block.ok 20 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_41 3234 734) data17_42)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 3234 734 (by decide +kernel)) holds17_42)

theorem holds16_38 : Block.ok 20 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_40 2684 1285) (Block.part data17_41 0 3234))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 2684 1285 (by decide +kernel)) (Block.ok.part holds17_41 0 3234 (by decide +kernel)))

theorem holds16_37 : Block.ok 20 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_39 2220 1748) (Block.part data17_40 0 2684))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 2220 1748 (by decide +kernel)) (Block.ok.part holds17_40 0 2684 (by decide +kernel)))

theorem holds16_36 : Block.ok 20 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_38 1775 2193) (Block.part data17_39 0 2220))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 1775 2193 (by decide +kernel)) (Block.ok.part holds17_39 0 2220 (by decide +kernel)))

theorem holds16_35 : Block.ok 20 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_37 1330 2639) (Block.part data17_38 0 1775))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 1330 2639 (by decide +kernel)) (Block.ok.part holds17_38 0 1775 (by decide +kernel)))

theorem holds16_34 : Block.ok 20 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_36 962 3006) (Block.part data17_37 0 1330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 962 3006 (by decide +kernel)) (Block.ok.part holds17_37 0 1330 (by decide +kernel)))

theorem holds16_33 : Block.ok 20 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_35 723 3245) (Block.part data17_36 0 962))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 723 3245 (by decide +kernel)) (Block.ok.part holds17_36 0 962 (by decide +kernel)))

theorem holds16_32 : Block.ok 20 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_34 624 3345) (Block.part data17_35 0 723))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 624 3345 (by decide +kernel)) (Block.ok.part holds17_35 0 723 (by decide +kernel)))

theorem holds16_31 : Block.ok 20 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_33 443 3525) (Block.part data17_34 0 624))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 443 3525 (by decide +kernel)) (Block.ok.part holds17_34 0 624 (by decide +kernel)))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_32 57 3911) (Block.part data17_33 0 443))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 57 3911 (by decide +kernel)) (Block.ok.part holds17_33 0 443 (by decide +kernel)))

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_30 3350 618) (Block.add data17_31 (Block.part data17_32 0 57)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3350 618 (by decide +kernel)) (Block.ok.add holds17_31 (Block.ok.part holds17_32 0 57 (by decide +kernel))))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_29 2747 1221) (Block.part data17_30 0 3350))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 2747 1221 (by decide +kernel)) (Block.ok.part holds17_30 0 3350 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_28 2267 1702) (Block.part data17_29 0 2747))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2267 1702 (by decide +kernel)) (Block.ok.part holds17_29 0 2747 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_27 1851 2117) (Block.part data17_28 0 2267))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1851 2117 (by decide +kernel)) (Block.ok.part holds17_28 0 2267 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_26 1477 2491) (Block.part data17_27 0 1851))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 1477 2491 (by decide +kernel)) (Block.ok.part holds17_27 0 1851 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_25 1115 2854) (Block.part data17_26 0 1477))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 1115 2854 (by decide +kernel)) (Block.ok.part holds17_26 0 1477 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_24 791 3177) (Block.part data17_25 0 1115))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 791 3177 (by decide +kernel)) (Block.ok.part holds17_25 0 1115 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_23 607 3361) (Block.part data17_24 0 791))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 607 3361 (by decide +kernel)) (Block.ok.part holds17_24 0 791 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_22 371 3598) (Block.part data17_23 0 607))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 371 3598 (by decide +kernel)) (Block.ok.part holds17_23 0 607 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_21 70 3898) (Block.part data17_22 0 371))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 70 3898 (by decide +kernel)) (Block.ok.part holds17_22 0 371 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_19 3757 211) (Block.add data17_20 (Block.part data17_21 0 70)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 3757 211 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 70 (by decide +kernel))))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_18 3489 479) (Block.part data17_19 0 3757))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 3489 479 (by decide +kernel)) (Block.ok.part holds17_19 0 3757 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_17 3017 952) (Block.part data17_18 0 3489))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3017 952 (by decide +kernel)) (Block.ok.part holds17_18 0 3489 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_16 2695 1273) (Block.part data17_17 0 3017))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2695 1273 (by decide +kernel)) (Block.ok.part holds17_17 0 3017 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_15 2390 1578) (Block.part data17_16 0 2695))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2390 1578 (by decide +kernel)) (Block.ok.part holds17_16 0 2695 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_14 2032 1937) (Block.part data17_15 0 2390))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2032 1937 (by decide +kernel)) (Block.ok.part holds17_15 0 2390 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_13 1711 2257) (Block.part data17_14 0 2032))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1711 2257 (by decide +kernel)) (Block.ok.part holds17_14 0 2032 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_12 1410 2558) (Block.part data17_13 0 1711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1410 2558 (by decide +kernel)) (Block.ok.part holds17_13 0 1711 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_11 1184 2785) (Block.part data17_12 0 1410))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 1184 2785 (by decide +kernel)) (Block.ok.part holds17_12 0 1410 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_10 986 2982) (Block.part data17_11 0 1184))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 986 2982 (by decide +kernel)) (Block.ok.part holds17_11 0 1184 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 841 3127) (Block.part data17_10 0 986))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 841 3127 (by decide +kernel)) (Block.ok.part holds17_10 0 986 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 915 3054) (Block.part data17_9 0 841))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 915 3054 (by decide +kernel)) (Block.ok.part holds17_9 0 841 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 810 3158) (Block.part data17_8 0 915))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 810 3158 (by decide +kernel)) (Block.ok.part holds17_8 0 915 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 745 3223) (Block.part data17_7 0 810))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 745 3223 (by decide +kernel)) (Block.ok.part holds17_7 0 810 (by decide +kernel)))
