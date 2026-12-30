module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S078S007.Data

/-! Terminal root 16. The kernel checks every transition on 161,938 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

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

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_0 2890 1085)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 2890 1085 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1699 1191)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1699 1191 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1699)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1699 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_2 1058 1772)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1058 1772 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 1779 1050) (Block.part data10_2 0 1058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1779 1050 (by decide +kernel)) (Block.ok.part holds10_2 0 1058 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2515 314) (Block.part data10_1 0 1779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2515 314 (by decide +kernel)) (Block.ok.part holds10_1 0 1779 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2515)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2515 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_3 1243 2307)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 1243 2307 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 2146 1404) (Block.part data9_3 0 1243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2146 1404 (by decide +kernel)) (Block.ok.part holds9_3 0 1243 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 2752 798) (Block.part data9_2 0 2146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2752 798 (by decide +kernel)) (Block.ok.part holds9_2 0 2146 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 3366 184) (Block.part data9_1 0 2752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3366 184 (by decide +kernel)) (Block.ok.part holds9_1 0 2752 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 3366)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 3366 (by decide +kernel))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.part data8_4 1864 2011)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 1864 2011 (by decide +kernel))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_4 58 1806)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 58 1806 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_3 2203 1671) (Block.part data8_4 0 58))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2203 1671 (by decide +kernel)) (Block.ok.part holds8_4 0 58 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_3 427 1776)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 427 1776 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_2 2708 1167) (Block.part data8_3 0 427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2708 1167 (by decide +kernel)) (Block.ok.part holds8_3 0 427 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_2 977 1731)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 977 1731 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 2829 1045) (Block.part data8_2 0 977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2829 1045 (by decide +kernel)) (Block.ok.part holds8_2 0 977 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 766 2063)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 766 2063 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2435 1439) (Block.part data8_1 0 766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2435 1439 (by decide +kernel)) (Block.ok.part holds8_1 0 766 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2435)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2435 (by decide +kernel))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.part data7_9 1068 2878)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_9 1068 2878 (by decide +kernel))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_8 2260 1685) (Block.part data7_9 0 1068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2260 1685 (by decide +kernel)) (Block.ok.part holds7_9 0 1068 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_7 3657 289) (Block.part data7_8 0 2260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3657 289 (by decide +kernel)) (Block.ok.part holds7_8 0 2260 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_7 1080 2577)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 1080 2577 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_6 2359 1586) (Block.part data7_7 0 1080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2359 1586 (by decide +kernel)) (Block.ok.part holds7_7 0 1080 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_5 3598 347) (Block.part data7_6 0 2359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3598 347 (by decide +kernel)) (Block.ok.part holds7_6 0 2359 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.part data7_5 1034 2564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 1034 2564 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_4 2539 1407) (Block.part data7_5 0 1034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2539 1407 (by decide +kernel)) (Block.ok.part holds7_5 0 1034 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_4 1 2538)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 1 2538 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_3 1208 2737) (Block.part data7_4 0 1))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1208 2737 (by decide +kernel)) (Block.ok.part holds7_4 0 1 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_2 2485 1461) (Block.part data7_3 0 1208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2485 1461 (by decide +kernel)) (Block.ok.part holds7_3 0 1208 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 3805 140) (Block.part data7_2 0 2485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3805 140 (by decide +kernel)) (Block.ok.part holds7_2 0 2485 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 1213 2592)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1213 2592 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2728 1217) (Block.part data7_1 0 1213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2728 1217 (by decide +kernel)) (Block.ok.part holds7_1 0 1213 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2728)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2728 (by decide +kernel))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_13 3611 245) data6_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3611 245 (by decide +kernel)) holds6_14)

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_12 3550 306) (Block.part data6_13 0 3611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 3550 306 (by decide +kernel)) (Block.ok.part holds6_13 0 3611 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_11 3705 152) (Block.part data6_12 0 3550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 3705 152 (by decide +kernel)) (Block.ok.part holds6_12 0 3550 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_10 3837 19) (Block.part data6_11 0 3705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 3837 19 (by decide +kernel)) (Block.ok.part holds6_11 0 3705 (by decide +kernel)))
