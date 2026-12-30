module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S081S004.Data

/-! Terminal root 16. The kernel checks every transition on 157,317 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1170 503)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1170 503 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 605 565)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 605 565 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 605)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 605 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_2 1614 1145)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1614 1145 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_2 531 1083)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 531 1083 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_1 2202 557) (Block.part data4_2 0 531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2202 557 (by decide +kernel)) (Block.ok.part holds4_2 0 531 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_1 1157 1045)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1157 1045 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 329 828)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 329 828 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 2253 506) (Block.part data4_1 0 329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2253 506 (by decide +kernel)) (Block.ok.part holds4_1 0 329 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1321 932)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1321 932 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1321)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1321 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.part data3_7 1375 2382)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 1375 2382 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_6 2752 1004) (Block.part data3_7 0 1375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2752 1004 (by decide +kernel)) (Block.ok.part holds3_7 0 1375 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_6 501 2251)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 501 2251 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_5 1970 1787) (Block.part data3_6 0 501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1970 1787 (by decide +kernel)) (Block.ok.part holds3_6 0 501 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_4 3152 604) (Block.part data3_5 0 1970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3152 604 (by decide +kernel)) (Block.ok.part holds3_5 0 1970 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_4 754 2398)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 754 2398 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_3 2188 1569) (Block.part data3_4 0 754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2188 1569 (by decide +kernel)) (Block.ok.part holds3_4 0 754 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 3659 97) (Block.part data3_3 0 2188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3659 97 (by decide +kernel)) (Block.ok.part holds3_3 0 2188 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 1224 2435)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 1224 2435 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 2790 967) (Block.part data3_2 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2790 967 (by decide +kernel)) (Block.ok.part holds3_2 0 1224 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 676 2114)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 676 2114 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2342 1414) (Block.part data3_1 0 676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2342 1414 (by decide +kernel)) (Block.ok.part holds3_1 0 676 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2342)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2342 (by decide +kernel))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.part data2_12 241 3541)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_12 241 3541 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_11 496 3285) (Block.part data2_12 0 241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 496 3285 (by decide +kernel)) (Block.ok.part holds2_12 0 241 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_10 610 3171) (Block.part data2_11 0 496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 610 3171 (by decide +kernel)) (Block.ok.part holds2_11 0 496 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 683 3099) (Block.part data2_10 0 610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 683 3099 (by decide +kernel)) (Block.ok.part holds2_10 0 610 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 887 2894) (Block.part data2_9 0 683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 887 2894 (by decide +kernel)) (Block.ok.part holds2_9 0 683 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 1056 2725) (Block.part data2_8 0 887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1056 2725 (by decide +kernel)) (Block.ok.part holds2_8 0 887 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 1390 2392) (Block.part data2_7 0 1056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1390 2392 (by decide +kernel)) (Block.ok.part holds2_7 0 1056 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1634 2147) (Block.part data2_6 0 1390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1634 2147 (by decide +kernel)) (Block.ok.part holds2_6 0 1390 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1841 1940) (Block.part data2_5 0 1634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1841 1940 (by decide +kernel)) (Block.ok.part holds2_5 0 1634 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1965 1817) (Block.part data2_4 0 1841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1965 1817 (by decide +kernel)) (Block.ok.part holds2_4 0 1841 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2402 1379) (Block.part data2_3 0 1965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2402 1379 (by decide +kernel)) (Block.ok.part holds2_3 0 1965 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2758 1023) (Block.part data2_2 0 2402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2758 1023 (by decide +kernel)) (Block.ok.part holds2_2 0 2402 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3329 452) (Block.part data2_1 0 2758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3329 452 (by decide +kernel)) (Block.ok.part holds2_1 0 2758 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3329)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3329 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_12 3203 564) data1_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 3203 564 (by decide +kernel)) holds1_13)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 2676 1091) (Block.part data1_12 0 3203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 2676 1091 (by decide +kernel)) (Block.ok.part holds1_12 0 3203 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 1995 1772) (Block.part data1_11 0 2676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 1995 1772 (by decide +kernel)) (Block.ok.part holds1_11 0 2676 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 1456 2311) (Block.part data1_10 0 1995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1456 2311 (by decide +kernel)) (Block.ok.part holds1_10 0 1995 (by decide +kernel)))
