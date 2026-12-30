module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S089S000.Data

/-! Terminal root 16. The kernel checks every transition on 161,455 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089S000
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

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_0 2709 1134)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 2709 1134 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1221 1488)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1221 1488 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1221)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1221 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_2 2055 1956)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 2055 1956 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_2 136 1919)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 136 1919 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_1 2309 1702) (Block.part data5_2 0 136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2309 1702 (by decide +kernel)) (Block.ok.part holds5_2 0 136 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 521 1788)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 521 1788 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 2894 1117) (Block.part data5_1 0 521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2894 1117 (by decide +kernel)) (Block.ok.part holds5_1 0 521 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1185 1709)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1185 1709 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1185)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1185 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_6 1136 2541)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_6 1136 2541 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 1996 1680) (Block.part data4_6 0 1136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1996 1680 (by decide +kernel)) (Block.ok.part holds4_6 0 1136 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 2699 978) (Block.part data4_5 0 1996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2699 978 (by decide +kernel)) (Block.ok.part holds4_5 0 1996 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 3344 332) (Block.part data4_4 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3344 332 (by decide +kernel)) (Block.ok.part holds4_4 0 2699 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 3596 81) (Block.part data4_3 0 3344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3596 81 (by decide +kernel)) (Block.ok.part holds4_3 0 3344 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_2 335 3261)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 335 3261 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 1208 2468) (Block.part data4_2 0 335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1208 2468 (by decide +kernel)) (Block.ok.part holds4_2 0 335 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2239 1437) (Block.part data4_1 0 1208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2239 1437 (by decide +kernel)) (Block.ok.part holds4_1 0 1208 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2239)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2239 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_8 1027 2822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_8 1027 2822 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_7 1781 2067) (Block.part data3_8 0 1027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1781 2067 (by decide +kernel)) (Block.ok.part holds3_8 0 1027 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_6 2387 1461) (Block.part data3_7 0 1781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2387 1461 (by decide +kernel)) (Block.ok.part holds3_7 0 1781 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 2970 878) (Block.part data3_6 0 2387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2970 878 (by decide +kernel)) (Block.ok.part holds3_6 0 2387 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 3596 253) (Block.part data3_5 0 2970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3596 253 (by decide +kernel)) (Block.ok.part holds3_5 0 2970 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_4 297 3299)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 297 3299 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 822 3026) (Block.part data3_4 0 297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 822 3026 (by decide +kernel)) (Block.ok.part holds3_4 0 297 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 1483 2365) (Block.part data3_3 0 822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1483 2365 (by decide +kernel)) (Block.ok.part holds3_3 0 822 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 2080 1768) (Block.part data3_2 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2080 1768 (by decide +kernel)) (Block.ok.part holds3_2 0 1483 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2709 1139) (Block.part data3_1 0 2080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2709 1139 (by decide +kernel)) (Block.ok.part holds3_1 0 2080 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2709)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2709 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.part data2_10 443 3472)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 443 3472 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 681 3234) (Block.part data2_10 0 443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 681 3234 (by decide +kernel)) (Block.ok.part holds2_10 0 443 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 733 3181) (Block.part data2_9 0 681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 733 3181 (by decide +kernel)) (Block.ok.part holds2_9 0 681 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 754 3161) (Block.part data2_8 0 733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 754 3161 (by decide +kernel)) (Block.ok.part holds2_8 0 733 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 822 3093) (Block.part data2_7 0 754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 822 3093 (by decide +kernel)) (Block.ok.part holds2_7 0 754 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1014 2900) (Block.part data2_6 0 822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1014 2900 (by decide +kernel)) (Block.ok.part holds2_6 0 822 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1332 2583) (Block.part data2_5 0 1014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1332 2583 (by decide +kernel)) (Block.ok.part holds2_5 0 1014 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1771 2144) (Block.part data2_4 0 1332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1771 2144 (by decide +kernel)) (Block.ok.part holds2_4 0 1332 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2109 1805) (Block.part data2_3 0 1771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2109 1805 (by decide +kernel)) (Block.ok.part holds2_3 0 1771 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2595 1320) (Block.part data2_2 0 2109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2595 1320 (by decide +kernel)) (Block.ok.part holds2_2 0 2109 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3033 881) (Block.part data2_1 0 2595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3033 881 (by decide +kernel)) (Block.ok.part holds2_1 0 2595 (by decide +kernel)))
