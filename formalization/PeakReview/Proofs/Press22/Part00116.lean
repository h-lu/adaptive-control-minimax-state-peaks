module

public import PeakReview.Proofs.Press22.Part00110

/-! Terminal root 22. The kernel checks every transition on 146,140 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds27_32 : Block.ok 22 data27_32 :=
  Block.pass (b := (Block.add (Block.part data28_37 978 3086) (Block.part data28_38 0 1527))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_37 978 3086 (by decide +kernel)) (Block.ok.part holds28_38 0 1527 (by decide +kernel)))

theorem holds27_31 : Block.ok 22 data27_31 :=
  Block.pass (b := (Block.add (Block.part data28_36 457 3607) (Block.part data28_37 0 978))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_36 457 3607 (by decide +kernel)) (Block.ok.part holds28_37 0 978 (by decide +kernel)))

theorem holds27_30 : Block.ok 22 data27_30 :=
  Block.pass (b := (Block.add (Block.part data28_34 4009 55) (Block.add data28_35 (Block.part data28_36 0 457)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_34 4009 55 (by decide +kernel)) (Block.ok.add holds28_35 (Block.ok.part holds28_36 0 457 (by decide +kernel))))

theorem holds27_29 : Block.ok 22 data27_29 :=
  Block.pass (b := (Block.add (Block.part data28_33 3453 611) (Block.part data28_34 0 4009))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_33 3453 611 (by decide +kernel)) (Block.ok.part holds28_34 0 4009 (by decide +kernel)))

theorem holds27_28 : Block.ok 22 data27_28 :=
  Block.pass (b := (Block.add (Block.part data28_32 3066 998) (Block.part data28_33 0 3453))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_32 3066 998 (by decide +kernel)) (Block.ok.part holds28_33 0 3453 (by decide +kernel)))

theorem holds27_27 : Block.ok 22 data27_27 :=
  Block.pass (b := (Block.add (Block.part data28_31 2714 1350) (Block.part data28_32 0 3066))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_31 2714 1350 (by decide +kernel)) (Block.ok.part holds28_32 0 3066 (by decide +kernel)))

theorem holds27_26 : Block.ok 22 data27_26 :=
  Block.pass (b := (Block.add (Block.part data28_30 2289 1775) (Block.part data28_31 0 2714))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_30 2289 1775 (by decide +kernel)) (Block.ok.part holds28_31 0 2714 (by decide +kernel)))

theorem holds27_25 : Block.ok 22 data27_25 :=
  Block.pass (b := (Block.add (Block.part data28_29 1818 2246) (Block.part data28_30 0 2289))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_29 1818 2246 (by decide +kernel)) (Block.ok.part holds28_30 0 2289 (by decide +kernel)))

theorem holds27_24 : Block.ok 22 data27_24 :=
  Block.pass (b := (Block.add (Block.part data28_28 1213 2851) (Block.part data28_29 0 1818))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_28 1213 2851 (by decide +kernel)) (Block.ok.part holds28_29 0 1818 (by decide +kernel)))

theorem holds27_23 : Block.ok 22 data27_23 :=
  Block.pass (b := (Block.add (Block.part data28_27 568 3496) (Block.part data28_28 0 1213))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_27 568 3496 (by decide +kernel)) (Block.ok.part holds28_28 0 1213 (by decide +kernel)))

theorem holds27_22 : Block.ok 22 data27_22 :=
  Block.pass (b := (Block.add (Block.part data28_26 20 4044) (Block.part data28_27 0 568))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_26 20 4044 (by decide +kernel)) (Block.ok.part holds28_27 0 568 (by decide +kernel)))

theorem holds27_21 : Block.ok 22 data27_21 :=
  Block.pass (b := (Block.add (Block.part data28_24 3421 643) (Block.add data28_25 (Block.part data28_26 0 20)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_24 3421 643 (by decide +kernel)) (Block.ok.add holds28_25 (Block.ok.part holds28_26 0 20 (by decide +kernel))))

theorem holds27_20 : Block.ok 22 data27_20 :=
  Block.pass (b := (Block.add (Block.part data28_23 2618 1446) (Block.part data28_24 0 3421))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_23 2618 1446 (by decide +kernel)) (Block.ok.part holds28_24 0 3421 (by decide +kernel)))

theorem holds27_19 : Block.ok 22 data27_19 :=
  Block.pass (b := (Block.add (Block.part data28_22 1770 2295) (Block.part data28_23 0 2618))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_22 1770 2295 (by decide +kernel)) (Block.ok.part holds28_23 0 2618 (by decide +kernel)))

theorem holds27_18 : Block.ok 22 data27_18 :=
  Block.pass (b := (Block.add (Block.part data28_21 1054 3010) (Block.part data28_22 0 1770))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_21 1054 3010 (by decide +kernel)) (Block.ok.part holds28_22 0 1770 (by decide +kernel)))

theorem holds27_17 : Block.ok 22 data27_17 :=
  Block.pass (b := (Block.add (Block.part data28_20 182 3882) (Block.part data28_21 0 1054))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_20 182 3882 (by decide +kernel)) (Block.ok.part holds28_21 0 1054 (by decide +kernel)))

theorem holds27_16 : Block.ok 22 data27_16 :=
  Block.pass (b := (Block.add (Block.part data28_18 3428 636) (Block.add data28_19 (Block.part data28_20 0 182)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_18 3428 636 (by decide +kernel)) (Block.ok.add holds28_19 (Block.ok.part holds28_20 0 182 (by decide +kernel))))

theorem holds27_15 : Block.ok 22 data27_15 :=
  Block.pass (b := (Block.add (Block.part data28_17 2667 1397) (Block.part data28_18 0 3428))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_17 2667 1397 (by decide +kernel)) (Block.ok.part holds28_18 0 3428 (by decide +kernel)))

theorem holds27_14 : Block.ok 22 data27_14 :=
  Block.pass (b := (Block.add (Block.part data28_16 1937 2127) (Block.part data28_17 0 2667))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_16 1937 2127 (by decide +kernel)) (Block.ok.part holds28_17 0 2667 (by decide +kernel)))

theorem holds27_13 : Block.ok 22 data27_13 :=
  Block.pass (b := (Block.add (Block.part data28_15 1142 2922) (Block.part data28_16 0 1937))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_15 1142 2922 (by decide +kernel)) (Block.ok.part holds28_16 0 1937 (by decide +kernel)))

theorem holds27_12 : Block.ok 22 data27_12 :=
  Block.pass (b := (Block.add (Block.part data28_14 276 3788) (Block.part data28_15 0 1142))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_14 276 3788 (by decide +kernel)) (Block.ok.part holds28_15 0 1142 (by decide +kernel)))

theorem holds27_11 : Block.ok 22 data27_11 :=
  Block.pass (b := (Block.add (Block.part data28_12 3598 466) (Block.add data28_13 (Block.part data28_14 0 276)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_12 3598 466 (by decide +kernel)) (Block.ok.add holds28_13 (Block.ok.part holds28_14 0 276 (by decide +kernel))))

theorem holds27_10 : Block.ok 22 data27_10 :=
  Block.pass (b := (Block.add (Block.part data28_11 2681 1383) (Block.part data28_12 0 3598))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_11 2681 1383 (by decide +kernel)) (Block.ok.part holds28_12 0 3598 (by decide +kernel)))

theorem holds27_9 : Block.ok 22 data27_9 :=
  Block.pass (b := (Block.add (Block.part data28_10 1837 2227) (Block.part data28_11 0 2681))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_10 1837 2227 (by decide +kernel)) (Block.ok.part holds28_11 0 2681 (by decide +kernel)))

theorem holds27_8 : Block.ok 22 data27_8 :=
  Block.pass (b := (Block.add (Block.part data28_9 1032 3032) (Block.part data28_10 0 1837))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_9 1032 3032 (by decide +kernel)) (Block.ok.part holds28_10 0 1837 (by decide +kernel)))

theorem holds27_7 : Block.ok 22 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_8 163 3901) (Block.part data28_9 0 1032))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_8 163 3901 (by decide +kernel)) (Block.ok.part holds28_9 0 1032 (by decide +kernel)))

theorem holds27_6 : Block.ok 22 data27_6 :=
  Block.pass (b := (Block.add (Block.part data28_6 3530 534) (Block.add data28_7 (Block.part data28_8 0 163)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 3530 534 (by decide +kernel)) (Block.ok.add holds28_7 (Block.ok.part holds28_8 0 163 (by decide +kernel))))

theorem holds27_5 : Block.ok 22 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_5 2852 1212) (Block.part data28_6 0 3530))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 2852 1212 (by decide +kernel)) (Block.ok.part holds28_6 0 3530 (by decide +kernel)))

theorem holds27_4 : Block.ok 22 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_4 2167 1897) (Block.part data28_5 0 2852))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 2167 1897 (by decide +kernel)) (Block.ok.part holds28_5 0 2852 (by decide +kernel)))

theorem holds27_3 : Block.ok 22 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_3 1554 2510) (Block.part data28_4 0 2167))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 1554 2510 (by decide +kernel)) (Block.ok.part holds28_4 0 2167 (by decide +kernel)))

theorem holds27_2 : Block.ok 22 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_2 908 3156) (Block.part data28_3 0 1554))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 908 3156 (by decide +kernel)) (Block.ok.part holds28_3 0 1554 (by decide +kernel)))

theorem holds27_1 : Block.ok 22 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_1 381 3683) (Block.part data28_2 0 908))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 381 3683 (by decide +kernel)) (Block.ok.part holds28_2 0 908 (by decide +kernel)))

theorem holds27_0 : Block.ok 22 data27_0 :=
  Block.pass (b := (Block.add data28_0 (Block.part data28_1 0 381))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds28_0 (Block.ok.part holds28_1 0 381 (by decide +kernel)))

theorem holds26_45 : Block.ok 22 data26_45 :=
  Block.pass (b := (Block.add (Block.part data27_56 3279 783) data27_57)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_56 3279 783 (by decide +kernel)) holds27_57)

theorem holds26_44 : Block.ok 22 data26_44 :=
  Block.pass (b := (Block.add (Block.part data27_55 2329 1733) (Block.part data27_56 0 3279))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_55 2329 1733 (by decide +kernel)) (Block.ok.part holds27_56 0 3279 (by decide +kernel)))

theorem holds26_43 : Block.ok 22 data26_43 :=
  Block.pass (b := (Block.add (Block.part data27_54 1361 2701) (Block.part data27_55 0 2329))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_54 1361 2701 (by decide +kernel)) (Block.ok.part holds27_55 0 2329 (by decide +kernel)))
