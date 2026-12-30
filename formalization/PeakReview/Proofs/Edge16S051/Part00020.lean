module

public import PeakReview.Proofs.Edge16S051.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,769 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_25 2627 1351) (Block.part data24_26 0 2833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 2627 1351 (by decide +kernel)) (Block.ok.part holds24_26 0 2833 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_24 2421 1557) (Block.part data24_25 0 2627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 2421 1557 (by decide +kernel)) (Block.ok.part holds24_25 0 2627 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_23 2140 1838) (Block.part data24_24 0 2421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 2140 1838 (by decide +kernel)) (Block.ok.part holds24_24 0 2421 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_22 1920 2059) (Block.part data24_23 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 1920 2059 (by decide +kernel)) (Block.ok.part holds24_23 0 2140 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_21 1640 2338) (Block.part data24_22 0 1920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 1640 2338 (by decide +kernel)) (Block.ok.part holds24_22 0 1920 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_20 1225 2753) (Block.part data24_21 0 1640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 1225 2753 (by decide +kernel)) (Block.ok.part holds24_21 0 1640 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_19 787 3191) (Block.part data24_20 0 1225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 787 3191 (by decide +kernel)) (Block.ok.part holds24_20 0 1225 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_18 213 3766) (Block.part data24_19 0 787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 213 3766 (by decide +kernel)) (Block.ok.part holds24_19 0 787 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_16 3587 391) (Block.add data24_17 (Block.part data24_18 0 213)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 3587 391 (by decide +kernel)) (Block.ok.add holds24_17 (Block.ok.part holds24_18 0 213 (by decide +kernel))))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_15 3064 914) (Block.part data24_16 0 3587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 3064 914 (by decide +kernel)) (Block.ok.part holds24_16 0 3587 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_14 2443 1536) (Block.part data24_15 0 3064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 2443 1536 (by decide +kernel)) (Block.ok.part holds24_15 0 3064 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_13 1908 2070) (Block.part data24_14 0 2443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 1908 2070 (by decide +kernel)) (Block.ok.part holds24_14 0 2443 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_12 1384 2594) (Block.part data24_13 0 1908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 1384 2594 (by decide +kernel)) (Block.ok.part holds24_13 0 1908 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_11 802 3177) (Block.part data24_12 0 1384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 802 3177 (by decide +kernel)) (Block.ok.part holds24_12 0 1384 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_10 126 3852) (Block.part data24_11 0 802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 126 3852 (by decide +kernel)) (Block.ok.part holds24_11 0 802 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_8 3489 489) (Block.add data24_9 (Block.part data24_10 0 126)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3489 489 (by decide +kernel)) (Block.ok.add holds24_9 (Block.ok.part holds24_10 0 126 (by decide +kernel))))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 2900 1079) (Block.part data24_8 0 3489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 2900 1079 (by decide +kernel)) (Block.ok.part holds24_8 0 3489 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_6 2476 1502) (Block.part data24_7 0 2900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 2476 1502 (by decide +kernel)) (Block.ok.part holds24_7 0 2900 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_5 2142 1836) (Block.part data24_6 0 2476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 2142 1836 (by decide +kernel)) (Block.ok.part holds24_6 0 2476 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 1801 2177) (Block.part data24_5 0 2142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1801 2177 (by decide +kernel)) (Block.ok.part holds24_5 0 2142 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 1429 2550) (Block.part data24_4 0 1801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1429 2550 (by decide +kernel)) (Block.ok.part holds24_4 0 1801 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 1071 2907) (Block.part data24_3 0 1429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1071 2907 (by decide +kernel)) (Block.ok.part holds24_3 0 1429 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 671 3307) (Block.part data24_2 0 1071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 671 3307 (by decide +kernel)) (Block.ok.part holds24_2 0 1071 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 671 (by decide +kernel)))

theorem holds22_52 : Block.ok 16 data22_52 :=
  Block.pass (b := (Block.part data23_51 418 3588)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_51 418 3588 (by decide +kernel))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part data23_50 837 3169) (Block.part data23_51 0 418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_50 837 3169 (by decide +kernel)) (Block.ok.part holds23_51 0 418 (by decide +kernel)))

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part data23_49 1244 2761) (Block.part data23_50 0 837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_49 1244 2761 (by decide +kernel)) (Block.ok.part holds23_50 0 837 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.add (Block.part data23_48 1645 2361) (Block.part data23_49 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_48 1645 2361 (by decide +kernel)) (Block.ok.part holds23_49 0 1244 (by decide +kernel)))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part data23_47 1947 2058) (Block.part data23_48 0 1645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_47 1947 2058 (by decide +kernel)) (Block.ok.part holds23_48 0 1645 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part data23_46 2345 1661) (Block.part data23_47 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_46 2345 1661 (by decide +kernel)) (Block.ok.part holds23_47 0 1947 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_45 2664 1341) (Block.part data23_46 0 2345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_45 2664 1341 (by decide +kernel)) (Block.ok.part holds23_46 0 2345 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_44 2843 1163) (Block.part data23_45 0 2664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_44 2843 1163 (by decide +kernel)) (Block.ok.part holds23_45 0 2664 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_43 3084 922) (Block.part data23_44 0 2843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_43 3084 922 (by decide +kernel)) (Block.ok.part holds23_44 0 2843 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_42 3283 722) (Block.part data23_43 0 3084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 3283 722 (by decide +kernel)) (Block.ok.part holds23_43 0 3084 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_41 3545 461) (Block.part data23_42 0 3283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 3545 461 (by decide +kernel)) (Block.ok.part holds23_42 0 3283 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_40 3757 248) (Block.part data23_41 0 3545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 3757 248 (by decide +kernel)) (Block.ok.part holds23_41 0 3545 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_39 3952 54) (Block.part data23_40 0 3757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 3952 54 (by decide +kernel)) (Block.ok.part holds23_40 0 3757 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.part data23_39 249 3703)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_39 249 3703 (by decide +kernel))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_38 464 3541) (Block.part data23_39 0 249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 464 3541 (by decide +kernel)) (Block.ok.part holds23_39 0 249 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_37 770 3236) (Block.part data23_38 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 770 3236 (by decide +kernel)) (Block.ok.part holds23_38 0 464 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_36 1199 2806) (Block.part data23_37 0 770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 1199 2806 (by decide +kernel)) (Block.ok.part holds23_37 0 770 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_35 1592 2414) (Block.part data23_36 0 1199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 1592 2414 (by decide +kernel)) (Block.ok.part holds23_36 0 1199 (by decide +kernel)))
