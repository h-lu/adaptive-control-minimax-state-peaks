module

public import PeakReview.Proofs.Edge20S006.Part00013

/-! Terminal root 20. The kernel checks every transition on 165,612 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 1091 2812) (Block.part data22_8 0 1207))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1091 2812 (by decide +kernel)) (Block.ok.part holds22_8 0 1207 (by decide +kernel)))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 1019 2883) (Block.part data22_7 0 1091))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1019 2883 (by decide +kernel)) (Block.ok.part holds22_7 0 1091 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 1174 2729) (Block.part data22_6 0 1019))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1174 2729 (by decide +kernel)) (Block.ok.part holds22_6 0 1019 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1349 2553) (Block.part data22_5 0 1174))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1349 2553 (by decide +kernel)) (Block.ok.part holds22_5 0 1174 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 1531 2372) (Block.part data22_4 0 1349))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1531 2372 (by decide +kernel)) (Block.ok.part holds22_4 0 1349 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 1731 2171) (Block.part data22_3 0 1531))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1731 2171 (by decide +kernel)) (Block.ok.part holds22_3 0 1531 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2167 1736) (Block.part data22_2 0 1731))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2167 1736 (by decide +kernel)) (Block.ok.part holds22_2 0 1731 (by decide +kernel)))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2980 922) (Block.part data22_1 0 2167))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2980 922 (by decide +kernel)) (Block.ok.part holds22_1 0 2167 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2980)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2980 (by decide +kernel))

theorem holds20_21 : Block.ok 20 data20_21 :=
  Block.pass (b := (Block.part data21_18 445 3582)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_18 445 3582 (by decide +kernel))

theorem holds20_20 : Block.ok 20 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_17 1052 2974) (Block.part data21_18 0 445))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 1052 2974 (by decide +kernel)) (Block.ok.part holds21_18 0 445 (by decide +kernel)))

theorem holds20_19 : Block.ok 20 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_16 1853 2173) (Block.part data21_17 0 1052))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 1853 2173 (by decide +kernel)) (Block.ok.part holds21_17 0 1052 (by decide +kernel)))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_15 3052 974) (Block.part data21_16 0 1853))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3052 974 (by decide +kernel)) (Block.ok.part holds21_16 0 1853 (by decide +kernel)))

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.part data21_15 495 2557)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 495 2557 (by decide +kernel))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_14 1707 2319) (Block.part data21_15 0 495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1707 2319 (by decide +kernel)) (Block.ok.part holds21_15 0 495 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_13 2505 1521) (Block.part data21_14 0 1707))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2505 1521 (by decide +kernel)) (Block.ok.part holds21_14 0 1707 (by decide +kernel)))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_12 2948 1078) (Block.part data21_13 0 2505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2948 1078 (by decide +kernel)) (Block.ok.part holds21_13 0 2505 (by decide +kernel)))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_11 3342 684) (Block.part data21_12 0 2948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3342 684 (by decide +kernel)) (Block.ok.part holds21_12 0 2948 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_10 3583 443) (Block.part data21_11 0 3342))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3583 443 (by decide +kernel)) (Block.ok.part holds21_11 0 3342 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_9 3795 231) (Block.part data21_10 0 3583))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3795 231 (by decide +kernel)) (Block.ok.part holds21_10 0 3583 (by decide +kernel)))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_8 3963 63) (Block.part data21_9 0 3795))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3963 63 (by decide +kernel)) (Block.ok.part holds21_9 0 3795 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.part data21_8 115 3848)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 115 3848 (by decide +kernel))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 187 3839) (Block.part data21_8 0 115))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 187 3839 (by decide +kernel)) (Block.ok.part holds21_8 0 115 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 265 3761) (Block.part data21_7 0 187))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 265 3761 (by decide +kernel)) (Block.ok.part holds21_7 0 187 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 646 3380) (Block.part data21_6 0 265))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 646 3380 (by decide +kernel)) (Block.ok.part holds21_6 0 265 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 846 3180) (Block.part data21_5 0 646))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 846 3180 (by decide +kernel)) (Block.ok.part holds21_5 0 646 (by decide +kernel)))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 1128 2898) (Block.part data21_4 0 846))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1128 2898 (by decide +kernel)) (Block.ok.part holds21_4 0 846 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1490 2536) (Block.part data21_3 0 1128))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1490 2536 (by decide +kernel)) (Block.ok.part holds21_3 0 1128 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2192 1834) (Block.part data21_2 0 1490))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2192 1834 (by decide +kernel)) (Block.ok.part holds21_2 0 1490 (by decide +kernel)))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3023 1003) (Block.part data21_1 0 2192))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3023 1003 (by decide +kernel)) (Block.ok.part holds21_1 0 2192 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3023)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3023 (by decide +kernel))

theorem holds19_25 : Block.ok 20 data19_25 :=
  Block.pass (b := (Block.part data20_21 136 3798)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_21 136 3798 (by decide +kernel))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_20 485 3449) (Block.part data20_21 0 136))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 485 3449 (by decide +kernel)) (Block.ok.part holds20_21 0 136 (by decide +kernel)))

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_19 1126 2808) (Block.part data20_20 0 485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 1126 2808 (by decide +kernel)) (Block.ok.part holds20_20 0 485 (by decide +kernel)))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_18 1955 1979) (Block.part data20_19 0 1126))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 1955 1979 (by decide +kernel)) (Block.ok.part holds20_19 0 1126 (by decide +kernel)))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_17 3164 770) (Block.part data20_18 0 1955))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3164 770 (by decide +kernel)) (Block.ok.part holds20_18 0 1955 (by decide +kernel)))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.part data20_17 571 2593)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_17 571 2593 (by decide +kernel))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_16 1827 2107) (Block.part data20_17 0 571))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1827 2107 (by decide +kernel)) (Block.ok.part holds20_17 0 571 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_15 2929 1005) (Block.part data20_16 0 1827))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2929 1005 (by decide +kernel)) (Block.ok.part holds20_16 0 1827 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_14 3729 205) (Block.part data20_15 0 2929))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3729 205 (by decide +kernel)) (Block.ok.part holds20_15 0 2929 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.part data20_14 217 3512)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_14 217 3512 (by decide +kernel))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 403 3531) (Block.part data20_14 0 217))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 403 3531 (by decide +kernel)) (Block.ok.part holds20_14 0 217 (by decide +kernel)))
