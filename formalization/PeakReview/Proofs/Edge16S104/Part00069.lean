module

public import PeakReview.Proofs.Edge16S104.Part00062

/-! Terminal root 16. The kernel checks every transition on 166,900 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_21 2630 1387) (Block.add data17_22 (Block.part data17_23 0 120)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 2630 1387 (by decide +kernel)) (Block.ok.add holds17_22 (Block.ok.part holds17_23 0 120 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_20 1136 2882) (Block.part data17_21 0 2630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 1136 2882 (by decide +kernel)) (Block.ok.part holds17_21 0 2630 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 3722 295) (Block.add data17_19 (Block.part data17_20 0 1136)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 3722 295 (by decide +kernel)) (Block.ok.add holds17_19 (Block.ok.part holds17_20 0 1136 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_17 2263 1755) (Block.part data17_18 0 3722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 2263 1755 (by decide +kernel)) (Block.ok.part holds17_18 0 3722 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_16 809 3208) (Block.part data17_17 0 2263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 809 3208 (by decide +kernel)) (Block.ok.part holds17_17 0 2263 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 3407 610) (Block.add data17_15 (Block.part data17_16 0 809)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 3407 610 (by decide +kernel)) (Block.ok.add holds17_15 (Block.ok.part holds17_16 0 809 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 1937 2081) (Block.part data17_14 0 3407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1937 2081 (by decide +kernel)) (Block.ok.part holds17_14 0 3407 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_12 386 3631) (Block.part data17_13 0 1937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 386 3631 (by decide +kernel)) (Block.ok.part holds17_13 0 1937 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 2970 1047) (Block.add data17_11 (Block.part data17_12 0 386)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2970 1047 (by decide +kernel)) (Block.ok.add holds17_11 (Block.ok.part holds17_12 0 386 (by decide +kernel))))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 1591 2426) (Block.part data17_10 0 2970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1591 2426 (by decide +kernel)) (Block.ok.part holds17_10 0 2970 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_8 174 3844) (Block.part data17_9 0 1591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 174 3844 (by decide +kernel)) (Block.ok.part holds17_9 0 1591 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 2798 1220) (Block.add data17_7 (Block.part data17_8 0 174)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2798 1220 (by decide +kernel)) (Block.ok.add holds17_7 (Block.ok.part holds17_8 0 174 (by decide +kernel))))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 1434 2583) (Block.part data17_6 0 2798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1434 2583 (by decide +kernel)) (Block.ok.part holds17_6 0 2798 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_4 16 4002) (Block.part data17_5 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 16 4002 (by decide +kernel)) (Block.ok.part holds17_5 0 1434 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2649 1369) (Block.add data17_3 (Block.part data17_4 0 16)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2649 1369 (by decide +kernel)) (Block.ok.add holds17_3 (Block.ok.part holds17_4 0 16 (by decide +kernel))))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1344 2673) (Block.part data17_2 0 2649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1344 2673 (by decide +kernel)) (Block.ok.part holds17_2 0 2649 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1344 (by decide +kernel)))

theorem holds15_36 : Block.ok 16 data15_36 :=
  Block.pass (b := (Block.add (Block.part data16_54 1838 2129) data16_55)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_54 1838 2129 (by decide +kernel)) holds16_55)

theorem holds15_35 : Block.ok 16 data15_35 :=
  Block.pass (b := (Block.add (Block.part data16_52 3502 464) (Block.add data16_53 (Block.part data16_54 0 1838)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_52 3502 464 (by decide +kernel)) (Block.ok.add holds16_53 (Block.ok.part holds16_54 0 1838 (by decide +kernel))))

theorem holds15_34 : Block.ok 16 data15_34 :=
  Block.pass (b := (Block.add (Block.part data16_51 1328 2639) (Block.part data16_52 0 3502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_51 1328 2639 (by decide +kernel)) (Block.ok.part holds16_52 0 3502 (by decide +kernel)))

theorem holds15_33 : Block.ok 16 data15_33 :=
  Block.pass (b := (Block.add (Block.part data16_49 3070 896) (Block.add data16_50 (Block.part data16_51 0 1328)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_49 3070 896 (by decide +kernel)) (Block.ok.add holds16_50 (Block.ok.part holds16_51 0 1328 (by decide +kernel))))

theorem holds15_32 : Block.ok 16 data15_32 :=
  Block.pass (b := (Block.add (Block.part data16_48 844 3123) (Block.part data16_49 0 3070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_48 844 3123 (by decide +kernel)) (Block.ok.part holds16_49 0 3070 (by decide +kernel)))

theorem holds15_31 : Block.ok 16 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_46 2531 1435) (Block.add data16_47 (Block.part data16_48 0 844)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_46 2531 1435 (by decide +kernel)) (Block.ok.add holds16_47 (Block.ok.part holds16_48 0 844 (by decide +kernel))))

theorem holds15_30 : Block.ok 16 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_45 335 3632) (Block.part data16_46 0 2531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_45 335 3632 (by decide +kernel)) (Block.ok.part holds16_46 0 2531 (by decide +kernel)))

theorem holds15_29 : Block.ok 16 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_43 1893 2073) (Block.add data16_44 (Block.part data16_45 0 335)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_43 1893 2073 (by decide +kernel)) (Block.ok.add holds16_44 (Block.ok.part holds16_45 0 335 (by decide +kernel))))

theorem holds15_28 : Block.ok 16 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_41 3614 353) (Block.add data16_42 (Block.part data16_43 0 1893)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_41 3614 353 (by decide +kernel)) (Block.ok.add holds16_42 (Block.ok.part holds16_43 0 1893 (by decide +kernel))))

theorem holds15_27 : Block.ok 16 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_40 1274 2692) (Block.part data16_41 0 3614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_40 1274 2692 (by decide +kernel)) (Block.ok.part holds16_41 0 3614 (by decide +kernel)))

theorem holds15_26 : Block.ok 16 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_38 2873 1094) (Block.add data16_39 (Block.part data16_40 0 1274)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 2873 1094 (by decide +kernel)) (Block.ok.add holds16_39 (Block.ok.part holds16_40 0 1274 (by decide +kernel))))

theorem holds15_25 : Block.ok 16 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_37 510 3456) (Block.part data16_38 0 2873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 510 3456 (by decide +kernel)) (Block.ok.part holds16_38 0 2873 (by decide +kernel)))

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_35 2064 1903) (Block.add data16_36 (Block.part data16_37 0 510)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 2064 1903 (by decide +kernel)) (Block.ok.add holds16_36 (Block.ok.part holds16_37 0 510 (by decide +kernel))))

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_33 3696 271) (Block.add data16_34 (Block.part data16_35 0 2064)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 3696 271 (by decide +kernel)) (Block.ok.add holds16_34 (Block.ok.part holds16_35 0 2064 (by decide +kernel))))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_32 1444 2523) (Block.part data16_33 0 3696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 1444 2523 (by decide +kernel)) (Block.ok.part holds16_33 0 3696 (by decide +kernel)))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_30 3273 694) (Block.add data16_31 (Block.part data16_32 0 1444)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 3273 694 (by decide +kernel)) (Block.ok.add holds16_31 (Block.ok.part holds16_32 0 1444 (by decide +kernel))))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_29 1041 2926) (Block.part data16_30 0 3273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 1041 2926 (by decide +kernel)) (Block.ok.part holds16_30 0 3273 (by decide +kernel)))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_27 2784 1183) (Block.add data16_28 (Block.part data16_29 0 1041)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 2784 1183 (by decide +kernel)) (Block.ok.add holds16_28 (Block.ok.part holds16_29 0 1041 (by decide +kernel))))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_26 555 3412) (Block.part data16_27 0 2784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 555 3412 (by decide +kernel)) (Block.ok.part holds16_27 0 2784 (by decide +kernel)))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_24 2388 1578) (Block.add data16_25 (Block.part data16_26 0 555)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2388 1578 (by decide +kernel)) (Block.ok.add holds16_25 (Block.ok.part holds16_26 0 555 (by decide +kernel))))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_23 238 3729) (Block.part data16_24 0 2388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 238 3729 (by decide +kernel)) (Block.ok.part holds16_24 0 2388 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_21 2194 1772) (Block.add data16_22 (Block.part data16_23 0 238)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 2194 1772 (by decide +kernel)) (Block.ok.add holds16_22 (Block.ok.part holds16_23 0 238 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_20 142 3825) (Block.part data16_21 0 2194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 142 3825 (by decide +kernel)) (Block.ok.part holds16_21 0 2194 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 2043 1923) (Block.add data16_19 (Block.part data16_20 0 142)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2043 1923 (by decide +kernel)) (Block.ok.add holds16_19 (Block.ok.part holds16_20 0 142 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 334 3633) (Block.part data16_18 0 2043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 334 3633 (by decide +kernel)) (Block.ok.part holds16_18 0 2043 (by decide +kernel)))
