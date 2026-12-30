module

public import PeakReview.Proofs.Press22.Part00140

/-! Terminal root 22. The kernel checks every transition on 165,964 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_2 : Block.ok 22 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_2 200 3790) (Block.part data23_3 0 303))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 200 3790 (by decide +kernel)) (Block.ok.part holds23_3 0 303 (by decide +kernel)))

theorem holds22_1 : Block.ok 22 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_1 73 3917) (Block.part data23_2 0 200))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 73 3917 (by decide +kernel)) (Block.ok.part holds23_2 0 200 (by decide +kernel)))

theorem holds22_0 : Block.ok 22 data22_0 :=
  Block.pass (b := (Block.add data23_0 (Block.part data23_1 0 73))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds23_0 (Block.ok.part holds23_1 0 73 (by decide +kernel)))

theorem holds21_21 : Block.ok 22 data21_21 :=
  Block.pass (b := (Block.part data22_22 127 3949)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_22 127 3949 (by decide +kernel))

theorem holds21_20 : Block.ok 22 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_21 29 4047) (Block.part data22_22 0 127))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 29 4047 (by decide +kernel)) (Block.ok.part holds22_22 0 127 (by decide +kernel)))

theorem holds21_19 : Block.ok 22 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_19 4046 29) (Block.add data22_20 (Block.part data22_21 0 29)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 4046 29 (by decide +kernel)) (Block.ok.add holds22_20 (Block.ok.part holds22_21 0 29 (by decide +kernel))))

theorem holds21_18 : Block.ok 22 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_18 3860 216) (Block.part data22_19 0 4046))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 3860 216 (by decide +kernel)) (Block.ok.part holds22_19 0 4046 (by decide +kernel)))

theorem holds21_17 : Block.ok 22 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_17 3675 401) (Block.part data22_18 0 3860))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 3675 401 (by decide +kernel)) (Block.ok.part holds22_18 0 3860 (by decide +kernel)))

theorem holds21_16 : Block.ok 22 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_16 3525 551) (Block.part data22_17 0 3675))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 3525 551 (by decide +kernel)) (Block.ok.part holds22_17 0 3675 (by decide +kernel)))

theorem holds21_15 : Block.ok 22 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_15 3453 622) (Block.part data22_16 0 3525))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3453 622 (by decide +kernel)) (Block.ok.part holds22_16 0 3525 (by decide +kernel)))

theorem holds21_14 : Block.ok 22 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_14 3324 752) (Block.part data22_15 0 3453))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3324 752 (by decide +kernel)) (Block.ok.part holds22_15 0 3453 (by decide +kernel)))

theorem holds21_13 : Block.ok 22 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_13 3111 965) (Block.part data22_14 0 3324))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 3111 965 (by decide +kernel)) (Block.ok.part holds22_14 0 3324 (by decide +kernel)))

theorem holds21_12 : Block.ok 22 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_12 2620 1456) (Block.part data22_13 0 3111))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2620 1456 (by decide +kernel)) (Block.ok.part holds22_13 0 3111 (by decide +kernel)))

theorem holds21_11 : Block.ok 22 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_11 2204 1871) (Block.part data22_12 0 2620))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2204 1871 (by decide +kernel)) (Block.ok.part holds22_12 0 2620 (by decide +kernel)))

theorem holds21_10 : Block.ok 22 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_10 1654 2422) (Block.part data22_11 0 2204))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1654 2422 (by decide +kernel)) (Block.ok.part holds22_11 0 2204 (by decide +kernel)))

theorem holds21_9 : Block.ok 22 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_9 1070 3006) (Block.part data22_10 0 1654))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1070 3006 (by decide +kernel)) (Block.ok.part holds22_10 0 1654 (by decide +kernel)))

theorem holds21_8 : Block.ok 22 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_8 1092 2984) (Block.part data22_9 0 1070))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1092 2984 (by decide +kernel)) (Block.ok.part holds22_9 0 1070 (by decide +kernel)))

theorem holds21_7 : Block.ok 22 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_7 804 3271) (Block.part data22_8 0 1092))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 804 3271 (by decide +kernel)) (Block.ok.part holds22_8 0 1092 (by decide +kernel)))

theorem holds21_6 : Block.ok 22 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_6 450 3626) (Block.part data22_7 0 804))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 450 3626 (by decide +kernel)) (Block.ok.part holds22_7 0 804 (by decide +kernel)))

theorem holds21_5 : Block.ok 22 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_5 84 3992) (Block.part data22_6 0 450))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 84 3992 (by decide +kernel)) (Block.ok.part holds22_6 0 450 (by decide +kernel)))

theorem holds21_4 : Block.ok 22 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_4 62 4014) (Block.part data22_5 0 84))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 62 4014 (by decide +kernel)) (Block.ok.part holds22_5 0 84 (by decide +kernel)))

theorem holds21_3 : Block.ok 22 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_3 3 4072) (Block.part data22_4 0 62))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3 4072 (by decide +kernel)) (Block.ok.part holds22_4 0 62 (by decide +kernel)))

theorem holds21_2 : Block.ok 22 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_2 5 4071) (Block.part data22_3 0 3))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 5 4071 (by decide +kernel)) (Block.ok.part holds22_3 0 3 (by decide +kernel)))

theorem holds21_1 : Block.ok 22 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3946 129) (Block.add data22_1 (Block.part data22_2 0 5)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3946 129 (by decide +kernel)) (Block.ok.add holds22_1 (Block.ok.part holds22_2 0 5 (by decide +kernel))))

theorem holds21_0 : Block.ok 22 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3946)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3946 (by decide +kernel))

theorem holds20_17 : Block.ok 22 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_20 3287 692) data21_21)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 3287 692 (by decide +kernel)) holds21_21)

theorem holds20_16 : Block.ok 22 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_19 2603 1376) (Block.part data21_20 0 3287))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2603 1376 (by decide +kernel)) (Block.ok.part holds21_20 0 3287 (by decide +kernel)))

theorem holds20_15 : Block.ok 22 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_18 1870 2109) (Block.part data21_19 0 2603))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 1870 2109 (by decide +kernel)) (Block.ok.part holds21_19 0 2603 (by decide +kernel)))

theorem holds20_14 : Block.ok 22 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_17 983 2996) (Block.part data21_18 0 1870))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 983 2996 (by decide +kernel)) (Block.ok.part holds21_18 0 1870 (by decide +kernel)))

theorem holds20_13 : Block.ok 22 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_16 417 3561) (Block.part data21_17 0 983))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 417 3561 (by decide +kernel)) (Block.ok.part holds21_17 0 983 (by decide +kernel)))

theorem holds20_12 : Block.ok 22 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_14 3671 308) (Block.add data21_15 (Block.part data21_16 0 417)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 3671 308 (by decide +kernel)) (Block.ok.add holds21_15 (Block.ok.part holds21_16 0 417 (by decide +kernel))))

theorem holds20_11 : Block.ok 22 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_13 2822 1157) (Block.part data21_14 0 3671))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2822 1157 (by decide +kernel)) (Block.ok.part holds21_14 0 3671 (by decide +kernel)))

theorem holds20_10 : Block.ok 22 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_12 2002 1977) (Block.part data21_13 0 2822))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2002 1977 (by decide +kernel)) (Block.ok.part holds21_13 0 2822 (by decide +kernel)))

theorem holds20_9 : Block.ok 22 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_11 1142 2836) (Block.part data21_12 0 2002))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1142 2836 (by decide +kernel)) (Block.ok.part holds21_12 0 2002 (by decide +kernel)))

theorem holds20_8 : Block.ok 22 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_10 127 3852) (Block.part data21_11 0 1142))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 127 3852 (by decide +kernel)) (Block.ok.part holds21_11 0 1142 (by decide +kernel)))

theorem holds20_7 : Block.ok 22 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_8 3134 845) (Block.add data21_9 (Block.part data21_10 0 127)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3134 845 (by decide +kernel)) (Block.ok.add holds21_9 (Block.ok.part holds21_10 0 127 (by decide +kernel))))

theorem holds20_6 : Block.ok 22 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_7 2242 1737) (Block.part data21_8 0 3134))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2242 1737 (by decide +kernel)) (Block.ok.part holds21_8 0 3134 (by decide +kernel)))

theorem holds20_5 : Block.ok 22 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_6 1145 2834) (Block.part data21_7 0 2242))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1145 2834 (by decide +kernel)) (Block.ok.part holds21_7 0 2242 (by decide +kernel)))

theorem holds20_4 : Block.ok 22 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 3917 62) (Block.add data21_5 (Block.part data21_6 0 1145)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3917 62 (by decide +kernel)) (Block.ok.add holds21_5 (Block.ok.part holds21_6 0 1145 (by decide +kernel))))

theorem holds20_3 : Block.ok 22 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 2839 1140) (Block.part data21_4 0 3917))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2839 1140 (by decide +kernel)) (Block.ok.part holds21_4 0 3917 (by decide +kernel)))

theorem holds20_2 : Block.ok 22 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 1758 2221) (Block.part data21_3 0 2839))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1758 2221 (by decide +kernel)) (Block.ok.part holds21_3 0 2839 (by decide +kernel)))

theorem holds20_1 : Block.ok 22 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 999 2980) (Block.part data21_2 0 1758))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 999 2980 (by decide +kernel)) (Block.ok.part holds21_2 0 1758 (by decide +kernel)))
