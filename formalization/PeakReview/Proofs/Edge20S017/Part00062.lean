module

public import PeakReview.Proofs.Edge20S017.Part00055

/-! Terminal root 20. The kernel checks every transition on 168,337 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 3315 658) (Block.add data17_7 (Block.part data17_8 0 22)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3315 658 (by decide +kernel)) (Block.ok.add holds17_7 (Block.ok.part holds17_8 0 22 (by decide +kernel))))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 2730 1242) (Block.part data17_6 0 3315))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2730 1242 (by decide +kernel)) (Block.ok.part holds17_6 0 3315 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 2120 1853) (Block.part data17_5 0 2730))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2120 1853 (by decide +kernel)) (Block.ok.part holds17_5 0 2730 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 1550 2422) (Block.part data17_4 0 2120))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1550 2422 (by decide +kernel)) (Block.ok.part holds17_4 0 2120 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 910 3063) (Block.part data17_3 0 1550))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 910 3063 (by decide +kernel)) (Block.ok.part holds17_3 0 1550 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 358 3614) (Block.part data17_2 0 910))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 358 3614 (by decide +kernel)) (Block.ok.part holds17_2 0 910 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 358))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 358 (by decide +kernel)))

theorem holds15_42 : Block.ok 20 data15_42 :=
  Block.pass (b := (Block.add (Block.part data16_49 3606 412) data16_50)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_49 3606 412 (by decide +kernel)) holds16_50)

theorem holds15_41 : Block.ok 20 data15_41 :=
  Block.pass (b := (Block.add (Block.part data16_48 3110 908) (Block.part data16_49 0 3606))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_48 3110 908 (by decide +kernel)) (Block.ok.part holds16_49 0 3606 (by decide +kernel)))

theorem holds15_40 : Block.ok 20 data15_40 :=
  Block.pass (b := (Block.add (Block.part data16_47 2492 1526) (Block.part data16_48 0 3110))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_47 2492 1526 (by decide +kernel)) (Block.ok.part holds16_48 0 3110 (by decide +kernel)))

theorem holds15_39 : Block.ok 20 data15_39 :=
  Block.pass (b := (Block.add (Block.part data16_46 1910 2108) (Block.part data16_47 0 2492))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_46 1910 2108 (by decide +kernel)) (Block.ok.part holds16_47 0 2492 (by decide +kernel)))

theorem holds15_38 : Block.ok 20 data15_38 :=
  Block.pass (b := (Block.add (Block.part data16_45 1257 2761) (Block.part data16_46 0 1910))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_45 1257 2761 (by decide +kernel)) (Block.ok.part holds16_46 0 1910 (by decide +kernel)))

theorem holds15_37 : Block.ok 20 data15_37 :=
  Block.pass (b := (Block.add (Block.part data16_44 613 3405) (Block.part data16_45 0 1257))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_44 613 3405 (by decide +kernel)) (Block.ok.part holds16_45 0 1257 (by decide +kernel)))

theorem holds15_36 : Block.ok 20 data15_36 :=
  Block.pass (b := (Block.add (Block.part data16_43 35 3982) (Block.part data16_44 0 613))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_43 35 3982 (by decide +kernel)) (Block.ok.part holds16_44 0 613 (by decide +kernel)))

theorem holds15_35 : Block.ok 20 data15_35 :=
  Block.pass (b := (Block.add (Block.part data16_41 3478 540) (Block.add data16_42 (Block.part data16_43 0 35)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_41 3478 540 (by decide +kernel)) (Block.ok.add holds16_42 (Block.ok.part holds16_43 0 35 (by decide +kernel))))

theorem holds15_34 : Block.ok 20 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_40 2907 1111) (Block.part data16_41 0 3478))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_40 2907 1111 (by decide +kernel)) (Block.ok.part holds16_41 0 3478 (by decide +kernel)))

theorem holds15_33 : Block.ok 20 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_39 2356 1662) (Block.part data16_40 0 2907))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_39 2356 1662 (by decide +kernel)) (Block.ok.part holds16_40 0 2907 (by decide +kernel)))

theorem holds15_32 : Block.ok 20 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_38 1807 2211) (Block.part data16_39 0 2356))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 1807 2211 (by decide +kernel)) (Block.ok.part holds16_39 0 2356 (by decide +kernel)))

theorem holds15_31 : Block.ok 20 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_37 1203 2815) (Block.part data16_38 0 1807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 1203 2815 (by decide +kernel)) (Block.ok.part holds16_38 0 1807 (by decide +kernel)))

theorem holds15_30 : Block.ok 20 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_36 713 3304) (Block.part data16_37 0 1203))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 713 3304 (by decide +kernel)) (Block.ok.part holds16_37 0 1203 (by decide +kernel)))

theorem holds15_29 : Block.ok 20 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_35 199 3819) (Block.part data16_36 0 713))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 199 3819 (by decide +kernel)) (Block.ok.part holds16_36 0 713 (by decide +kernel)))

theorem holds15_28 : Block.ok 20 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_33 3592 426) (Block.add data16_34 (Block.part data16_35 0 199)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 3592 426 (by decide +kernel)) (Block.ok.add holds16_34 (Block.ok.part holds16_35 0 199 (by decide +kernel))))

theorem holds15_27 : Block.ok 20 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_32 2926 1092) (Block.part data16_33 0 3592))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 2926 1092 (by decide +kernel)) (Block.ok.part holds16_33 0 3592 (by decide +kernel)))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_31 2303 1715) (Block.part data16_32 0 2926))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 2303 1715 (by decide +kernel)) (Block.ok.part holds16_32 0 2926 (by decide +kernel)))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_30 1228 2790) (Block.part data16_31 0 2303))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 1228 2790 (by decide +kernel)) (Block.ok.part holds16_31 0 2303 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_29 210 3807) (Block.part data16_30 0 1228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 210 3807 (by decide +kernel)) (Block.ok.part holds16_30 0 1228 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_27 3531 487) (Block.add data16_28 (Block.part data16_29 0 210)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 3531 487 (by decide +kernel)) (Block.ok.add holds16_28 (Block.ok.part holds16_29 0 210 (by decide +kernel))))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_26 2833 1185) (Block.part data16_27 0 3531))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 2833 1185 (by decide +kernel)) (Block.ok.part holds16_27 0 3531 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_25 2219 1799) (Block.part data16_26 0 2833))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 2219 1799 (by decide +kernel)) (Block.ok.part holds16_26 0 2833 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_24 1602 2416) (Block.part data16_25 0 2219))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 1602 2416 (by decide +kernel)) (Block.ok.part holds16_25 0 2219 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_23 865 3153) (Block.part data16_24 0 1602))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 865 3153 (by decide +kernel)) (Block.ok.part holds16_24 0 1602 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_22 88 3930) (Block.part data16_23 0 865))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 88 3930 (by decide +kernel)) (Block.ok.part holds16_23 0 865 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_20 3139 879) (Block.add data16_21 (Block.part data16_22 0 88)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 3139 879 (by decide +kernel)) (Block.ok.add holds16_21 (Block.ok.part holds16_22 0 88 (by decide +kernel))))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_19 2082 1936) (Block.part data16_20 0 3139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2082 1936 (by decide +kernel)) (Block.ok.part holds16_20 0 3139 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_18 887 3131) (Block.part data16_19 0 2082))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 887 3131 (by decide +kernel)) (Block.ok.part holds16_19 0 2082 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_16 3855 163) (Block.add data16_17 (Block.part data16_18 0 887)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 3855 163 (by decide +kernel)) (Block.ok.add holds16_17 (Block.ok.part holds16_18 0 887 (by decide +kernel))))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_15 2820 1198) (Block.part data16_16 0 3855))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2820 1198 (by decide +kernel)) (Block.ok.part holds16_16 0 3855 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_14 1786 2231) (Block.part data16_15 0 2820))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1786 2231 (by decide +kernel)) (Block.ok.part holds16_15 0 2820 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_13 727 3291) (Block.part data16_14 0 1786))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 727 3291 (by decide +kernel)) (Block.ok.part holds16_14 0 1786 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_11 3904 114) (Block.add data16_12 (Block.part data16_13 0 727)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 3904 114 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 727 (by decide +kernel))))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 2986 1032) (Block.part data16_11 0 3904))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 2986 1032 (by decide +kernel)) (Block.ok.part holds16_11 0 3904 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 2078 1940) (Block.part data16_10 0 2986))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 2078 1940 (by decide +kernel)) (Block.ok.part holds16_10 0 2986 (by decide +kernel)))
