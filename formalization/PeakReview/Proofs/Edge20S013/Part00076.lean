module

public import PeakReview.Proofs.Edge20S013.Part00069

/-! Terminal root 20. The kernel checks every transition on 163,968 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 2382 1547) (Block.part data13_8 0 3341))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 2382 1547 (by decide +kernel)) (Block.ok.part holds13_8 0 3341 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 1186 2743) (Block.part data13_7 0 2382))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 1186 2743 (by decide +kernel)) (Block.ok.part holds13_7 0 2382 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_5 54 3875) (Block.part data13_6 0 1186))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 54 3875 (by decide +kernel)) (Block.ok.part holds13_6 0 1186 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2841 1088) (Block.add data13_4 (Block.part data13_5 0 54)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2841 1088 (by decide +kernel)) (Block.ok.add holds13_4 (Block.ok.part holds13_5 0 54 (by decide +kernel))))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1848 2081) (Block.part data13_3 0 2841))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1848 2081 (by decide +kernel)) (Block.ok.part holds13_3 0 2841 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 987 2942) (Block.part data13_2 0 1848))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 987 2942 (by decide +kernel)) (Block.ok.part holds13_2 0 1848 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 987))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 987 (by decide +kernel)))

theorem holds11_19 : Block.ok 20 data11_19 :=
  Block.pass (b := (Block.add (Block.part data12_20 3744 206) data12_21)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_20 3744 206 (by decide +kernel)) holds12_21)

theorem holds11_18 : Block.ok 20 data11_18 :=
  Block.pass (b := (Block.add (Block.part data12_19 3388 562) (Block.part data12_20 0 3744))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_19 3388 562 (by decide +kernel)) (Block.ok.part holds12_20 0 3744 (by decide +kernel)))

theorem holds11_17 : Block.ok 20 data11_17 :=
  Block.pass (b := (Block.add (Block.part data12_18 2953 997) (Block.part data12_19 0 3388))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_18 2953 997 (by decide +kernel)) (Block.ok.part holds12_19 0 3388 (by decide +kernel)))

theorem holds11_16 : Block.ok 20 data11_16 :=
  Block.pass (b := (Block.add (Block.part data12_17 2535 1415) (Block.part data12_18 0 2953))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_17 2535 1415 (by decide +kernel)) (Block.ok.part holds12_18 0 2953 (by decide +kernel)))

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_16 2089 1861) (Block.part data12_17 0 2535))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_16 2089 1861 (by decide +kernel)) (Block.ok.part holds12_17 0 2535 (by decide +kernel)))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_15 1577 2373) (Block.part data12_16 0 2089))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 1577 2373 (by decide +kernel)) (Block.ok.part holds12_16 0 2089 (by decide +kernel)))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_14 1096 2854) (Block.part data12_15 0 1577))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 1096 2854 (by decide +kernel)) (Block.ok.part holds12_15 0 1577 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_13 517 3433) (Block.part data12_14 0 1096))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 517 3433 (by decide +kernel)) (Block.ok.part holds12_14 0 1096 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_12 37 3913) (Block.part data12_13 0 517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 37 3913 (by decide +kernel)) (Block.ok.part holds12_13 0 517 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 3515 435) (Block.add data12_11 (Block.part data12_12 0 37)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 3515 435 (by decide +kernel)) (Block.ok.add holds12_11 (Block.ok.part holds12_12 0 37 (by decide +kernel))))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 3078 872) (Block.part data12_10 0 3515))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 3078 872 (by decide +kernel)) (Block.ok.part holds12_10 0 3515 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 2550 1400) (Block.part data12_9 0 3078))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 2550 1400 (by decide +kernel)) (Block.ok.part holds12_9 0 3078 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 2212 1738) (Block.part data12_8 0 2550))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 2212 1738 (by decide +kernel)) (Block.ok.part holds12_8 0 2550 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1875 2075) (Block.part data12_7 0 2212))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1875 2075 (by decide +kernel)) (Block.ok.part holds12_7 0 2212 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 1654 2296) (Block.part data12_6 0 1875))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1654 2296 (by decide +kernel)) (Block.ok.part holds12_6 0 1875 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 1414 2536) (Block.part data12_5 0 1654))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1414 2536 (by decide +kernel)) (Block.ok.part holds12_5 0 1654 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 1027 2923) (Block.part data12_4 0 1414))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 1027 2923 (by decide +kernel)) (Block.ok.part holds12_4 0 1414 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 624 3326) (Block.part data12_3 0 1027))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 624 3326 (by decide +kernel)) (Block.ok.part holds12_3 0 1027 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 276 3674) (Block.part data12_2 0 624))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 276 3674 (by decide +kernel)) (Block.ok.part holds12_2 0 624 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 276))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 276 (by decide +kernel)))

theorem holds10_19 : Block.ok 20 data10_19 :=
  Block.pass (b := (Block.part data11_19 86 3809)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_19 86 3809 (by decide +kernel))

theorem holds10_18 : Block.ok 20 data10_18 :=
  Block.pass (b := (Block.add (Block.part data11_18 246 3648) (Block.part data11_19 0 86))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_18 246 3648 (by decide +kernel)) (Block.ok.part holds11_19 0 86 (by decide +kernel)))

theorem holds10_17 : Block.ok 20 data10_17 :=
  Block.pass (b := (Block.add (Block.part data11_17 270 3624) (Block.part data11_18 0 246))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_17 270 3624 (by decide +kernel)) (Block.ok.part holds11_18 0 246 (by decide +kernel)))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.add (Block.part data11_16 290 3604) (Block.part data11_17 0 270))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_16 290 3604 (by decide +kernel)) (Block.ok.part holds11_17 0 270 (by decide +kernel)))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_15 163 3731) (Block.part data11_16 0 290))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_15 163 3731 (by decide +kernel)) (Block.ok.part holds11_16 0 290 (by decide +kernel)))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_14 58 3836) (Block.part data11_15 0 163))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 58 3836 (by decide +kernel)) (Block.ok.part holds11_15 0 163 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_12 3835 59) (Block.add data11_13 (Block.part data11_14 0 58)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 3835 59 (by decide +kernel)) (Block.ok.add holds11_13 (Block.ok.part holds11_14 0 58 (by decide +kernel))))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_11 3677 217) (Block.part data11_12 0 3835))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 3677 217 (by decide +kernel)) (Block.ok.part holds11_12 0 3835 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_10 3619 275) (Block.part data11_11 0 3677))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 3619 275 (by decide +kernel)) (Block.ok.part holds11_11 0 3677 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_9 3517 377) (Block.part data11_10 0 3619))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 3517 377 (by decide +kernel)) (Block.ok.part holds11_10 0 3619 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_8 3540 354) (Block.part data11_9 0 3517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3540 354 (by decide +kernel)) (Block.ok.part holds11_9 0 3517 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_7 3664 230) (Block.part data11_8 0 3540))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3664 230 (by decide +kernel)) (Block.ok.part holds11_8 0 3540 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 3663 231) (Block.part data11_7 0 3664))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3663 231 (by decide +kernel)) (Block.ok.part holds11_7 0 3664 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 3704 190) (Block.part data11_6 0 3663))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3704 190 (by decide +kernel)) (Block.ok.part holds11_6 0 3663 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 3653 241) (Block.part data11_5 0 3704))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3653 241 (by decide +kernel)) (Block.ok.part holds11_5 0 3704 (by decide +kernel)))
