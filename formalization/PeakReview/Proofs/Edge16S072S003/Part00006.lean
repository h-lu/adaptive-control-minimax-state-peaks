module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S072S003.Data

/-! Terminal root 16. The kernel checks every transition on 160,741 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1187 1247)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1187 1247 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1187)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1187 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2351 6) data9_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2351 6 (by decide +kernel)) holds9_1)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2351)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2351 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_1 2265 1641)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 2265 1641 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_1 598 1667)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 598 1667 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_0 2841 1064) (Block.part data8_1 0 598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2841 1064 (by decide +kernel)) (Block.ok.part holds8_1 0 598 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1427 1414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1427 1414 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1427)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1427 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_4 1185 2063)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 1185 2063 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_3 2382 866) (Block.part data7_4 0 1185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2382 866 (by decide +kernel)) (Block.ok.part holds7_4 0 1185 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_3 199 2183)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 199 2183 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_2 1543 1705) (Block.part data7_3 0 199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1543 1705 (by decide +kernel)) (Block.ok.part holds7_3 0 199 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 2354 894) (Block.part data7_2 0 1543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2354 894 (by decide +kernel)) (Block.ok.part holds7_2 0 1543 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 227 2127)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 227 2127 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 1610 1638) (Block.part data7_1 0 227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 1610 1638 (by decide +kernel)) (Block.ok.part holds7_1 0 227 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1610)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1610 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.part data6_7 902 3066)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_7 902 3066 (by decide +kernel))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_6 2081 1887) (Block.part data6_7 0 902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2081 1887 (by decide +kernel)) (Block.ok.part holds6_7 0 902 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_5 3241 726) (Block.part data6_6 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3241 726 (by decide +kernel)) (Block.ok.part holds6_6 0 2081 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.part data6_5 424 2817)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 424 2817 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_4 1772 2196) (Block.part data6_5 0 424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1772 2196 (by decide +kernel)) (Block.ok.part holds6_5 0 424 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_3 3330 638) (Block.part data6_4 0 1772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3330 638 (by decide +kernel)) (Block.ok.part holds6_4 0 1772 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_3 615 2715)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 615 2715 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 1759 2208) (Block.part data6_3 0 615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1759 2208 (by decide +kernel)) (Block.ok.part holds6_3 0 615 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 3062 906) (Block.part data6_2 0 1759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3062 906 (by decide +kernel)) (Block.ok.part holds6_2 0 1759 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 649 2413)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 649 2413 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2266 1701) (Block.part data6_1 0 649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2266 1701 (by decide +kernel)) (Block.ok.part holds6_1 0 649 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2266)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2266 (by decide +kernel))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.part data5_11 561 3140)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_11 561 3140 (by decide +kernel))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_10 1220 2481) (Block.part data5_11 0 561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1220 2481 (by decide +kernel)) (Block.ok.part holds5_11 0 561 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_9 1934 1766) (Block.part data5_10 0 1220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1934 1766 (by decide +kernel)) (Block.ok.part holds5_10 0 1220 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_8 2609 1092) (Block.part data5_9 0 1934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2609 1092 (by decide +kernel)) (Block.ok.part holds5_9 0 1934 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_7 3349 352) (Block.part data5_8 0 2609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3349 352 (by decide +kernel)) (Block.ok.part holds5_8 0 2609 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.part data5_7 373 2976)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_7 373 2976 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_6 1065 2635) (Block.part data5_7 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1065 2635 (by decide +kernel)) (Block.ok.part holds5_7 0 373 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_5 1953 1748) (Block.part data5_6 0 1065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 1953 1748 (by decide +kernel)) (Block.ok.part holds5_6 0 1065 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 2731 970) (Block.part data5_5 0 1953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2731 970 (by decide +kernel)) (Block.ok.part holds5_5 0 1953 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 3473 227) (Block.part data5_4 0 2731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3473 227 (by decide +kernel)) (Block.ok.part holds5_4 0 2731 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_3 645 2828)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 645 2828 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 1482 2219) (Block.part data5_3 0 645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1482 2219 (by decide +kernel)) (Block.ok.part holds5_3 0 645 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2287 1414) (Block.part data5_2 0 1482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2287 1414 (by decide +kernel)) (Block.ok.part holds5_2 0 1482 (by decide +kernel)))
