module

public import PeakReview.Proofs.Edge16S107.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,772 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S004.data0_8 398 3407) (Block.part Edge16S107S004.data0_9 0 632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S004.holds0_8 398 3407 (by decide +kernel)) (Block.ok.part Edge16S107S004.holds0_9 0 632 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S004.data0_7 77 3727) (Block.part Edge16S107S004.data0_8 0 398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S004.holds0_7 77 3727 (by decide +kernel)) (Block.ok.part Edge16S107S004.holds0_8 0 398 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S004.data0_5 3668 136) (Block.add Edge16S107S004.data0_6 (Block.part Edge16S107S004.data0_7 0 77)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S004.holds0_5 3668 136 (by decide +kernel)) (Block.ok.add Edge16S107S004.holds0_6 (Block.ok.part Edge16S107S004.holds0_7 0 77 (by decide +kernel))))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S004.data0_4 3535 270) (Block.part Edge16S107S004.data0_5 0 3668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S004.holds0_4 3535 270 (by decide +kernel)) (Block.ok.part Edge16S107S004.holds0_5 0 3668 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S004.data0_3 3342 462) (Block.part Edge16S107S004.data0_4 0 3535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S004.holds0_3 3342 462 (by decide +kernel)) (Block.ok.part Edge16S107S004.holds0_4 0 3535 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S004.data0_2 3067 738) (Block.part Edge16S107S004.data0_3 0 3342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S004.holds0_2 3067 738 (by decide +kernel)) (Block.ok.part Edge16S107S004.holds0_3 0 3342 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S004.data0_1 2746 1058) (Block.part Edge16S107S004.data0_2 0 3067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S004.holds0_1 2746 1058 (by decide +kernel)) (Block.ok.part Edge16S107S004.holds0_2 0 3067 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S004.data0_0 2454 1350) (Block.part Edge16S107S004.data0_1 0 2746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S004.holds0_0 2454 1350 (by decide +kernel)) (Block.ok.part Edge16S107S004.holds0_1 0 2746 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S003.data0_12 1998 1807) (Block.part Edge16S107S004.data0_0 0 2454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S003.holds0_12 1998 1807 (by decide +kernel)) (Block.ok.part Edge16S107S004.holds0_0 0 2454 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S003.data0_11 1446 2358) (Block.part Edge16S107S003.data0_12 0 1998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S003.holds0_11 1446 2358 (by decide +kernel)) (Block.ok.part Edge16S107S003.holds0_12 0 1998 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S003.data0_10 885 2920) (Block.part Edge16S107S003.data0_11 0 1446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S003.holds0_10 885 2920 (by decide +kernel)) (Block.ok.part Edge16S107S003.holds0_11 0 1446 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S003.data0_9 360 3444) (Block.part Edge16S107S003.data0_10 0 885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S003.holds0_9 360 3444 (by decide +kernel)) (Block.ok.part Edge16S107S003.holds0_10 0 885 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S003.data0_7 3673 131) (Block.add Edge16S107S003.data0_8 (Block.part Edge16S107S003.data0_9 0 360)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S003.holds0_7 3673 131 (by decide +kernel)) (Block.ok.add Edge16S107S003.holds0_8 (Block.ok.part Edge16S107S003.holds0_9 0 360 (by decide +kernel))))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S003.data0_6 3153 652) (Block.part Edge16S107S003.data0_7 0 3673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S003.holds0_6 3153 652 (by decide +kernel)) (Block.ok.part Edge16S107S003.holds0_7 0 3673 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S003.data0_5 2755 1049) (Block.part Edge16S107S003.data0_6 0 3153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S003.holds0_5 2755 1049 (by decide +kernel)) (Block.ok.part Edge16S107S003.holds0_6 0 3153 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S003.data0_4 2507 1298) (Block.part Edge16S107S003.data0_5 0 2755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S003.holds0_4 2507 1298 (by decide +kernel)) (Block.ok.part Edge16S107S003.holds0_5 0 2755 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S003.data0_3 2209 1595) (Block.part Edge16S107S003.data0_4 0 2507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S003.holds0_3 2209 1595 (by decide +kernel)) (Block.ok.part Edge16S107S003.holds0_4 0 2507 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S003.data0_2 2037 1768) (Block.part Edge16S107S003.data0_3 0 2209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S003.holds0_2 2037 1768 (by decide +kernel)) (Block.ok.part Edge16S107S003.holds0_3 0 2209 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S003.data0_1 1823 1981) (Block.part Edge16S107S003.data0_2 0 2037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S003.holds0_1 1823 1981 (by decide +kernel)) (Block.ok.part Edge16S107S003.holds0_2 0 2037 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S003.data0_0 1593 2211) (Block.part Edge16S107S003.data0_1 0 1823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S003.holds0_0 1593 2211 (by decide +kernel)) (Block.ok.part Edge16S107S003.holds0_1 0 1823 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S002.data0_12 1288 2517) (Block.part Edge16S107S003.data0_0 0 1593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S002.holds0_12 1288 2517 (by decide +kernel)) (Block.ok.part Edge16S107S003.holds0_0 0 1593 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S002.data0_11 830 2974) (Block.part Edge16S107S002.data0_12 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S002.holds0_11 830 2974 (by decide +kernel)) (Block.ok.part Edge16S107S002.holds0_12 0 1288 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S002.data0_10 269 3536) (Block.part Edge16S107S002.data0_11 0 830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S002.holds0_10 269 3536 (by decide +kernel)) (Block.ok.part Edge16S107S002.holds0_11 0 830 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S002.data0_8 3652 153) (Block.add Edge16S107S002.data0_9 (Block.part Edge16S107S002.data0_10 0 269)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S002.holds0_8 3652 153 (by decide +kernel)) (Block.ok.add Edge16S107S002.holds0_9 (Block.ok.part Edge16S107S002.holds0_10 0 269 (by decide +kernel))))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S002.data0_7 3341 463) (Block.part Edge16S107S002.data0_8 0 3652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S002.holds0_7 3341 463 (by decide +kernel)) (Block.ok.part Edge16S107S002.holds0_8 0 3652 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S002.data0_6 3098 707) (Block.part Edge16S107S002.data0_7 0 3341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S002.holds0_6 3098 707 (by decide +kernel)) (Block.ok.part Edge16S107S002.holds0_7 0 3341 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S002.data0_5 2952 852) (Block.part Edge16S107S002.data0_6 0 3098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S002.holds0_5 2952 852 (by decide +kernel)) (Block.ok.part Edge16S107S002.holds0_6 0 3098 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S002.data0_4 2694 1111) (Block.part Edge16S107S002.data0_5 0 2952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S002.holds0_4 2694 1111 (by decide +kernel)) (Block.ok.part Edge16S107S002.holds0_5 0 2952 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S002.data0_3 2423 1381) (Block.part Edge16S107S002.data0_4 0 2694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S002.holds0_3 2423 1381 (by decide +kernel)) (Block.ok.part Edge16S107S002.holds0_4 0 2694 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S002.data0_2 2114 1691) (Block.part Edge16S107S002.data0_3 0 2423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S002.holds0_2 2114 1691 (by decide +kernel)) (Block.ok.part Edge16S107S002.holds0_3 0 2423 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S002.data0_1 1886 1918) (Block.part Edge16S107S002.data0_2 0 2114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S002.holds0_1 1886 1918 (by decide +kernel)) (Block.ok.part Edge16S107S002.holds0_2 0 2114 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S002.data0_0 1756 2048) (Block.part Edge16S107S002.data0_1 0 1886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S002.holds0_0 1756 2048 (by decide +kernel)) (Block.ok.part Edge16S107S002.holds0_1 0 1886 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S001.data0_12 1658 2147) (Block.part Edge16S107S002.data0_0 0 1756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S001.holds0_12 1658 2147 (by decide +kernel)) (Block.ok.part Edge16S107S002.holds0_0 0 1756 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S001.data0_11 1505 2299) (Block.part Edge16S107S001.data0_12 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S001.holds0_11 1505 2299 (by decide +kernel)) (Block.ok.part Edge16S107S001.holds0_12 0 1658 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S001.data0_10 1179 2626) (Block.part Edge16S107S001.data0_11 0 1505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S001.holds0_10 1179 2626 (by decide +kernel)) (Block.ok.part Edge16S107S001.holds0_11 0 1505 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S001.data0_9 827 2977) (Block.part Edge16S107S001.data0_10 0 1179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S001.holds0_9 827 2977 (by decide +kernel)) (Block.ok.part Edge16S107S001.holds0_10 0 1179 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S001.data0_8 540 3265) (Block.part Edge16S107S001.data0_9 0 827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S001.holds0_8 540 3265 (by decide +kernel)) (Block.ok.part Edge16S107S001.holds0_9 0 827 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S001.data0_7 270 3534) (Block.part Edge16S107S001.data0_8 0 540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S001.holds0_7 270 3534 (by decide +kernel)) (Block.ok.part Edge16S107S001.holds0_8 0 540 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S001.data0_5 3767 37) (Block.add Edge16S107S001.data0_6 (Block.part Edge16S107S001.data0_7 0 270)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S001.holds0_5 3767 37 (by decide +kernel)) (Block.ok.add Edge16S107S001.holds0_6 (Block.ok.part Edge16S107S001.holds0_7 0 270 (by decide +kernel))))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S001.data0_4 3416 389) (Block.part Edge16S107S001.data0_5 0 3767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S001.holds0_4 3416 389 (by decide +kernel)) (Block.ok.part Edge16S107S001.holds0_5 0 3767 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S001.data0_3 3036 768) (Block.part Edge16S107S001.data0_4 0 3416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S001.holds0_3 3036 768 (by decide +kernel)) (Block.ok.part Edge16S107S001.holds0_4 0 3416 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S107S001.data0_2 2846 959) (Block.part Edge16S107S001.data0_3 0 3036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S107S001.holds0_2 2846 959 (by decide +kernel)) (Block.ok.part Edge16S107S001.holds0_3 0 3036 (by decide +kernel)))
