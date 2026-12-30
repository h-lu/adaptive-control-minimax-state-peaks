module

public import PeakReview.Proofs.Edge20S004.Part00006

/-! Terminal root 20. The kernel checks every transition on 165,343 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_9 : Block.ok 20 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_7 1385 2640) (Block.part data24_8 0 972))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 1385 2640 (by decide +kernel)) (Block.ok.part holds24_8 0 972 (by decide +kernel)))

theorem holds23_8 : Block.ok 20 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_6 1549 2476) (Block.part data24_7 0 1385))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1549 2476 (by decide +kernel)) (Block.ok.part holds24_7 0 1385 (by decide +kernel)))

theorem holds23_7 : Block.ok 20 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_5 1599 2425) (Block.part data24_6 0 1549))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1599 2425 (by decide +kernel)) (Block.ok.part holds24_6 0 1549 (by decide +kernel)))

theorem holds23_6 : Block.ok 20 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_4 1808 2217) (Block.part data24_5 0 1599))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1808 2217 (by decide +kernel)) (Block.ok.part holds24_5 0 1599 (by decide +kernel)))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_3 2074 1951) (Block.part data24_4 0 1808))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2074 1951 (by decide +kernel)) (Block.ok.part holds24_4 0 1808 (by decide +kernel)))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 2139 1885) (Block.part data24_3 0 2074))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2139 1885 (by decide +kernel)) (Block.ok.part holds24_3 0 2074 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 2917 1108) (Block.part data24_2 0 2139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2917 1108 (by decide +kernel)) (Block.ok.part holds24_2 0 2139 (by decide +kernel)))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.part data24_1 102 2815)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 102 2815 (by decide +kernel))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2032 1992) (Block.part data24_1 0 102))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2032 1992 (by decide +kernel)) (Block.ok.part holds24_1 0 102 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2032)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2032 (by decide +kernel))

theorem holds22_15 : Block.ok 20 data22_15 :=
  Block.pass (b := (Block.part data23_12 463 3527)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_12 463 3527 (by decide +kernel))

theorem holds22_14 : Block.ok 20 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_11 1026 2964) (Block.part data23_12 0 463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1026 2964 (by decide +kernel)) (Block.ok.part holds23_12 0 463 (by decide +kernel)))

theorem holds22_13 : Block.ok 20 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_10 1732 2258) (Block.part data23_11 0 1026))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 1732 2258 (by decide +kernel)) (Block.ok.part holds23_11 0 1026 (by decide +kernel)))

theorem holds22_12 : Block.ok 20 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_9 2289 1701) (Block.part data23_10 0 1732))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 2289 1701 (by decide +kernel)) (Block.ok.part holds23_10 0 1732 (by decide +kernel)))

theorem holds22_11 : Block.ok 20 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_8 2842 1148) (Block.part data23_9 0 2289))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2842 1148 (by decide +kernel)) (Block.ok.part holds23_9 0 2289 (by decide +kernel)))

theorem holds22_10 : Block.ok 20 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_7 3201 789) (Block.part data23_8 0 2842))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 3201 789 (by decide +kernel)) (Block.ok.part holds23_8 0 2842 (by decide +kernel)))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_6 3274 716) (Block.part data23_7 0 3201))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 3274 716 (by decide +kernel)) (Block.ok.part holds23_7 0 3201 (by decide +kernel)))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_5 3495 495) (Block.part data23_6 0 3274))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 3495 495 (by decide +kernel)) (Block.ok.part holds23_6 0 3274 (by decide +kernel)))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_4 3740 250) (Block.part data23_5 0 3495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3740 250 (by decide +kernel)) (Block.ok.part holds23_5 0 3495 (by decide +kernel)))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.part data23_4 148 3592)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 148 3592 (by decide +kernel))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 863 3127) (Block.part data23_4 0 148))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 863 3127 (by decide +kernel)) (Block.ok.part holds23_4 0 148 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 1671 2319) (Block.part data23_3 0 863))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1671 2319 (by decide +kernel)) (Block.ok.part holds23_3 0 863 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 2965 1025) (Block.part data23_2 0 1671))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2965 1025 (by decide +kernel)) (Block.ok.part holds23_2 0 1671 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.part data23_1 285 2680)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 285 2680 (by decide +kernel))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 1883 2106) (Block.part data23_1 0 285))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 1883 2106 (by decide +kernel)) (Block.ok.part holds23_1 0 285 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1883)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1883 (by decide +kernel))

theorem holds21_18 : Block.ok 20 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_14 3916 11) data22_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 3916 11 (by decide +kernel)) holds22_15)

theorem holds21_17 : Block.ok 20 data21_17 :=
  Block.pass (b := (Block.part data22_14 33 3883)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_14 33 3883 (by decide +kernel))

theorem holds21_16 : Block.ok 20 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_13 360 3567) (Block.part data22_14 0 33))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 360 3567 (by decide +kernel)) (Block.ok.part holds22_14 0 33 (by decide +kernel)))

theorem holds21_15 : Block.ok 20 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_12 578 3348) (Block.part data22_13 0 360))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 578 3348 (by decide +kernel)) (Block.ok.part holds22_13 0 360 (by decide +kernel)))

theorem holds21_14 : Block.ok 20 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_11 919 3008) (Block.part data22_12 0 578))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 919 3008 (by decide +kernel)) (Block.ok.part holds22_12 0 578 (by decide +kernel)))

theorem holds21_13 : Block.ok 20 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 1319 2608) (Block.part data22_11 0 919))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1319 2608 (by decide +kernel)) (Block.ok.part holds22_11 0 919 (by decide +kernel)))

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_9 1475 2451) (Block.part data22_10 0 1319))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1475 2451 (by decide +kernel)) (Block.ok.part holds22_10 0 1319 (by decide +kernel)))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 1613 2314) (Block.part data22_9 0 1475))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1613 2314 (by decide +kernel)) (Block.ok.part holds22_9 0 1475 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 1957 1970) (Block.part data22_8 0 1613))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 1957 1970 (by decide +kernel)) (Block.ok.part holds22_8 0 1613 (by decide +kernel)))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 2233 1693) (Block.part data22_7 0 1957))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2233 1693 (by decide +kernel)) (Block.ok.part holds22_7 0 1957 (by decide +kernel)))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_5 2424 1503) (Block.part data22_6 0 2233))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2424 1503 (by decide +kernel)) (Block.ok.part holds22_6 0 2233 (by decide +kernel)))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 2852 1075) (Block.part data22_5 0 2424))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2852 1075 (by decide +kernel)) (Block.ok.part holds22_5 0 2424 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_3 3352 574) (Block.part data22_4 0 2852))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3352 574 (by decide +kernel)) (Block.ok.part holds22_4 0 2852 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.part data22_3 720 2632)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 720 2632 (by decide +kernel))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 1753 2174) (Block.part data22_3 0 720))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1753 2174 (by decide +kernel)) (Block.ok.part holds22_3 0 720 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 2928 999) (Block.part data22_2 0 1753))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2928 999 (by decide +kernel)) (Block.ok.part holds22_2 0 1753 (by decide +kernel)))
