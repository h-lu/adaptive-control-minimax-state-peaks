module

public import PeakReview.Proofs.Edge16S102.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,790 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_21 3652 364) (Block.add data24_22 (Block.part data24_23 0 781)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 3652 364 (by decide +kernel)) (Block.ok.add holds24_22 (Block.ok.part holds24_23 0 781 (by decide +kernel))))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_20 2729 1286) (Block.part data24_21 0 3652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 2729 1286 (by decide +kernel)) (Block.ok.part holds24_21 0 3652 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_19 1977 2039) (Block.part data24_20 0 2729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 1977 2039 (by decide +kernel)) (Block.ok.part holds24_20 0 2729 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_18 1465 2551) (Block.part data24_19 0 1977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 1465 2551 (by decide +kernel)) (Block.ok.part holds24_19 0 1977 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_17 1022 2993) (Block.part data24_18 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 1022 2993 (by decide +kernel)) (Block.ok.part holds24_18 0 1465 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_16 856 3160) (Block.part data24_17 0 1022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 856 3160 (by decide +kernel)) (Block.ok.part holds24_17 0 1022 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_15 841 3175) (Block.part data24_16 0 856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 841 3175 (by decide +kernel)) (Block.ok.part holds24_16 0 856 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_14 795 3220) (Block.part data24_15 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 795 3220 (by decide +kernel)) (Block.ok.part holds24_15 0 841 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_13 1043 2973) (Block.part data24_14 0 795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 1043 2973 (by decide +kernel)) (Block.ok.part holds24_14 0 795 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_12 1339 2677) (Block.part data24_13 0 1043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 1339 2677 (by decide +kernel)) (Block.ok.part holds24_13 0 1043 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_11 1646 2369) (Block.part data24_12 0 1339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 1646 2369 (by decide +kernel)) (Block.ok.part holds24_12 0 1339 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_10 1975 2041) (Block.part data24_11 0 1646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 1975 2041 (by decide +kernel)) (Block.ok.part holds24_11 0 1646 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_9 2556 1460) (Block.part data24_10 0 1975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 2556 1460 (by decide +kernel)) (Block.ok.part holds24_10 0 1975 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_8 3102 913) (Block.part data24_9 0 2556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3102 913 (by decide +kernel)) (Block.ok.part holds24_9 0 2556 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_7 3622 394) (Block.part data24_8 0 3102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 3622 394 (by decide +kernel)) (Block.ok.part holds24_8 0 3102 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.part data24_7 44 3578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_7 44 3578 (by decide +kernel))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_6 579 3437) (Block.part data24_7 0 44))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 579 3437 (by decide +kernel)) (Block.ok.part holds24_7 0 44 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 1168 2847) (Block.part data24_6 0 579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1168 2847 (by decide +kernel)) (Block.ok.part holds24_6 0 579 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 1502 2514) (Block.part data24_5 0 1168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1502 2514 (by decide +kernel)) (Block.ok.part holds24_5 0 1168 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 2031 1985) (Block.part data24_4 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2031 1985 (by decide +kernel)) (Block.ok.part holds24_4 0 1502 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 2543 1472) (Block.part data24_3 0 2031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2543 1472 (by decide +kernel)) (Block.ok.part holds24_3 0 2031 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3090 926) (Block.part data24_2 0 2543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3090 926 (by decide +kernel)) (Block.ok.part holds24_2 0 2543 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3458 557) (Block.part data24_1 0 3090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3458 557 (by decide +kernel)) (Block.ok.part holds24_1 0 3090 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3458)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3458 (by decide +kernel))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part data23_50 2884 1130) data23_51)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_50 2884 1130 (by decide +kernel)) holds23_51)

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part data23_49 1757 2256) (Block.part data23_50 0 2884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_49 1757 2256 (by decide +kernel)) (Block.ok.part holds23_50 0 2884 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_48 482 3532) (Block.part data23_49 0 1757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_48 482 3532 (by decide +kernel)) (Block.ok.part holds23_49 0 1757 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_46 3382 631) (Block.add data23_47 (Block.part data23_48 0 482)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_46 3382 631 (by decide +kernel)) (Block.ok.add holds23_47 (Block.ok.part holds23_48 0 482 (by decide +kernel))))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_45 2048 1966) (Block.part data23_46 0 3382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_45 2048 1966 (by decide +kernel)) (Block.ok.part holds23_46 0 3382 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_44 690 3323) (Block.part data23_45 0 2048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_44 690 3323 (by decide +kernel)) (Block.ok.part holds23_45 0 2048 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_42 3367 647) (Block.add data23_43 (Block.part data23_44 0 690)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 3367 647 (by decide +kernel)) (Block.ok.add holds23_43 (Block.ok.part holds23_44 0 690 (by decide +kernel))))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_41 2176 1837) (Block.part data23_42 0 3367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 2176 1837 (by decide +kernel)) (Block.ok.part holds23_42 0 3367 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_40 1094 2920) (Block.part data23_41 0 2176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 1094 2920 (by decide +kernel)) (Block.ok.part holds23_41 0 2176 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_38 3877 137) (Block.add data23_39 (Block.part data23_40 0 1094)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 3877 137 (by decide +kernel)) (Block.ok.add holds23_39 (Block.ok.part holds23_40 0 1094 (by decide +kernel))))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_37 2982 1032) (Block.part data23_38 0 3877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 2982 1032 (by decide +kernel)) (Block.ok.part holds23_38 0 3877 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_36 1953 2060) (Block.part data23_37 0 2982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_36 1953 2060 (by decide +kernel)) (Block.ok.part holds23_37 0 2982 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_35 917 3097) (Block.part data23_36 0 1953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 917 3097 (by decide +kernel)) (Block.ok.part holds23_36 0 1953 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_33 4005 8) (Block.add data23_34 (Block.part data23_35 0 917)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 4005 8 (by decide +kernel)) (Block.ok.add holds23_34 (Block.ok.part holds23_35 0 917 (by decide +kernel))))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_32 2915 1099) (Block.part data23_33 0 4005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 2915 1099 (by decide +kernel)) (Block.ok.part holds23_33 0 4005 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_31 2022 1991) (Block.part data23_32 0 2915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 2022 1991 (by decide +kernel)) (Block.ok.part holds23_32 0 2915 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_30 1216 2798) (Block.part data23_31 0 2022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 1216 2798 (by decide +kernel)) (Block.ok.part holds23_31 0 2022 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_29 456 3558) (Block.part data23_30 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 456 3558 (by decide +kernel)) (Block.ok.part holds23_30 0 1216 (by decide +kernel)))
