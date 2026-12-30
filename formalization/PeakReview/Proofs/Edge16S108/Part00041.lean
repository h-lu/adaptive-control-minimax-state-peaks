module

public import PeakReview.Proofs.Edge16S108.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,720 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S108
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.part data22_17 183 2688)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_17 183 2688 (by decide +kernel))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_16 1521 2398) (Block.part data22_17 0 183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 1521 2398 (by decide +kernel)) (Block.ok.part holds22_17 0 183 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_15 2791 1129) (Block.part data22_16 0 1521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 2791 1129 (by decide +kernel)) (Block.ok.part holds22_16 0 1521 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_14 3870 49) (Block.part data22_15 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3870 49 (by decide +kernel)) (Block.ok.part holds22_15 0 2791 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.part data22_14 1085 2785)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_14 1085 2785 (by decide +kernel))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_13 2094 1825) (Block.part data22_14 0 1085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2094 1825 (by decide +kernel)) (Block.ok.part holds22_14 0 1085 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_12 3178 741) (Block.part data22_13 0 2094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 3178 741 (by decide +kernel)) (Block.ok.part holds22_13 0 2094 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.part data22_12 239 2939)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_12 239 2939 (by decide +kernel))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_11 1288 2631) (Block.part data22_12 0 239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1288 2631 (by decide +kernel)) (Block.ok.part holds22_12 0 239 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 2186 1733) (Block.part data22_11 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2186 1733 (by decide +kernel)) (Block.ok.part holds22_11 0 1288 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_9 3083 836) (Block.part data22_10 0 2186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 3083 836 (by decide +kernel)) (Block.ok.part holds22_10 0 2186 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.part data22_9 95 2988)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_9 95 2988 (by decide +kernel))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 1002 2917) (Block.part data22_9 0 95))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1002 2917 (by decide +kernel)) (Block.ok.part holds22_9 0 95 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 1835 2085) (Block.part data22_8 0 1002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1835 2085 (by decide +kernel)) (Block.ok.part holds22_8 0 1002 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 2649 1270) (Block.part data22_7 0 1835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2649 1270 (by decide +kernel)) (Block.ok.part holds22_7 0 1835 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 3378 541) (Block.part data22_6 0 2649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3378 541 (by decide +kernel)) (Block.ok.part holds22_6 0 2649 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_5 164 3214)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 164 3214 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 879 3040) (Block.part data22_5 0 164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 879 3040 (by decide +kernel)) (Block.ok.part holds22_5 0 164 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 1622 2297) (Block.part data22_4 0 879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1622 2297 (by decide +kernel)) (Block.ok.part holds22_4 0 879 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2309 1610) (Block.part data22_3 0 1622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2309 1610 (by decide +kernel)) (Block.ok.part holds22_3 0 1622 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2982 937) (Block.part data22_2 0 2309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2982 937 (by decide +kernel)) (Block.ok.part holds22_2 0 2309 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3507 412) (Block.part data22_1 0 2982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3507 412 (by decide +kernel)) (Block.ok.part holds22_1 0 2982 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3507)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3507 (by decide +kernel))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.part data21_44 1487 2539)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_44 1487 2539 (by decide +kernel))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_43 2824 1202) (Block.part data21_44 0 1487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 2824 1202 (by decide +kernel)) (Block.ok.part holds21_44 0 1487 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.part data21_43 244 2580)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_43 244 2580 (by decide +kernel))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_42 1483 2543) (Block.part data21_43 0 244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 1483 2543 (by decide +kernel)) (Block.ok.part holds21_43 0 244 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_41 2415 1611) (Block.part data21_42 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 2415 1611 (by decide +kernel)) (Block.ok.part holds21_42 0 1483 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_40 3364 662) (Block.part data21_41 0 2415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 3364 662 (by decide +kernel)) (Block.ok.part holds21_41 0 2415 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.part data21_40 317 3047)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_40 317 3047 (by decide +kernel))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_39 1115 2910) (Block.part data21_40 0 317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 1115 2910 (by decide +kernel)) (Block.ok.part holds21_40 0 317 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_38 1881 2145) (Block.part data21_39 0 1115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 1881 2145 (by decide +kernel)) (Block.ok.part holds21_39 0 1115 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_37 2886 1140) (Block.part data21_38 0 1881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 2886 1140 (by decide +kernel)) (Block.ok.part holds21_38 0 1881 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_36 3921 105) (Block.part data21_37 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 3921 105 (by decide +kernel)) (Block.ok.part holds21_37 0 2886 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.part data21_36 1008 2913)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_36 1008 2913 (by decide +kernel))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_35 2189 1837) (Block.part data21_36 0 1008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 2189 1837 (by decide +kernel)) (Block.ok.part holds21_36 0 1008 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_34 3453 573) (Block.part data21_35 0 2189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 3453 573 (by decide +kernel)) (Block.ok.part holds21_35 0 2189 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.part data21_34 598 2855)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_34 598 2855 (by decide +kernel))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_33 1663 2362) (Block.part data21_34 0 598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 1663 2362 (by decide +kernel)) (Block.ok.part holds21_34 0 598 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_32 2826 1200) (Block.part data21_33 0 1663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2826 1200 (by decide +kernel)) (Block.ok.part holds21_33 0 1663 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.part data21_32 38 2788)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_32 38 2788 (by decide +kernel))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_31 1178 2848) (Block.part data21_32 0 38))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 1178 2848 (by decide +kernel)) (Block.ok.part holds21_32 0 38 (by decide +kernel)))
