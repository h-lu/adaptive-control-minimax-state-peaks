module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107S011.Data

/-! Terminal root 16. The kernel checks every transition on 159,778 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S011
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
  Block.pass (b := (Block.part data11_0 2706 1162)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 2706 1162 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1454 1252)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1454 1252 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1454)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1454 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_2 1814 1390)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1814 1390 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_2 189 1625)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 189 1625 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 1693 1510) (Block.part data10_2 0 189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1693 1510 (by decide +kernel)) (Block.ok.part holds10_2 0 189 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2550 653) (Block.part data10_1 0 1693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2550 653 (by decide +kernel)) (Block.ok.part holds10_1 0 1693 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2550)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2550 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_4 2983 908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 2983 908 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.part data9_4 1985 998)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 1985 998 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_4 747 1238)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 747 1238 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_3 3271 620) (Block.part data9_4 0 747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3271 620 (by decide +kernel)) (Block.ok.part holds9_4 0 747 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_3 2071 1200)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 2071 1200 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_3 651 1420)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 651 1420 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_2 2917 973) (Block.part data9_3 0 651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2917 973 (by decide +kernel)) (Block.ok.part holds9_3 0 651 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_2 1470 1447)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 1470 1447 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_2 202 1268)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 202 1268 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 2531 1360) (Block.part data9_2 0 202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2531 1360 (by decide +kernel)) (Block.ok.part holds9_2 0 202 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 627 1904)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 627 1904 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2447 1443) (Block.part data9_1 0 627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2447 1443 (by decide +kernel)) (Block.ok.part holds9_1 0 627 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2447)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2447 (by decide +kernel))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.part data8_12 2041 1805)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_12 2041 1805 (by decide +kernel))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.part data8_12 245 1796)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_12 245 1796 (by decide +kernel))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_11 2165 1680) (Block.part data8_12 0 245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2165 1680 (by decide +kernel)) (Block.ok.part holds8_12 0 245 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.part data8_11 110 2055)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_11 110 2055 (by decide +kernel))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_10 1891 1954) (Block.part data8_11 0 110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 1891 1954 (by decide +kernel)) (Block.ok.part holds8_11 0 110 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_9 3595 250) (Block.part data8_10 0 1891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 3595 250 (by decide +kernel)) (Block.ok.part holds8_10 0 1891 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_9 1390 2205)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_9 1390 2205 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_8 3080 766) (Block.part data8_9 0 1390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 3080 766 (by decide +kernel)) (Block.ok.part holds8_9 0 1390 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.part data8_8 999 2081)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 999 2081 (by decide +kernel))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_7 2770 1075) (Block.part data8_8 0 999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2770 1075 (by decide +kernel)) (Block.ok.part holds8_8 0 999 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.part data8_7 644 2126)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_7 644 2126 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_6 2515 1330) (Block.part data8_7 0 644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2515 1330 (by decide +kernel)) (Block.ok.part holds8_7 0 644 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.part data8_6 458 2057)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 458 2057 (by decide +kernel))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_5 2131 1714) (Block.part data8_6 0 458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2131 1714 (by decide +kernel)) (Block.ok.part holds8_6 0 458 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_4 3631 215) (Block.part data8_5 0 2131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 3631 215 (by decide +kernel)) (Block.ok.part holds8_5 0 2131 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_4 1358 2273)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 1358 2273 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_3 3062 783) (Block.part data8_4 0 1358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3062 783 (by decide +kernel)) (Block.ok.part holds8_4 0 1358 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_3 814 2248)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 814 2248 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 2355 1490) (Block.part data8_3 0 814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2355 1490 (by decide +kernel)) (Block.ok.part holds8_3 0 814 (by decide +kernel)))
