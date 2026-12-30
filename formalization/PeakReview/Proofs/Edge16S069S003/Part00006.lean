module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S069S003.Data

/-! Terminal root 16. The kernel checks every transition on 159,416 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1655 2125)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1655 2125 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1655)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1655 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 1910 1632)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1910 1632 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 3410 132) (Block.part data7_1 0 1910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3410 132 (by decide +kernel)) (Block.ok.part holds7_1 0 1910 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1930 1480)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1930 1480 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1930)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1930 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_3 1782 1514)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 1782 1514 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_2 3170 126) (Block.part data6_3 0 1782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 3170 126 (by decide +kernel)) (Block.ok.part holds6_3 0 1782 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_2 1184 1986)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 1184 1986 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_1 2902 394) (Block.part data6_2 0 1184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2902 394 (by decide +kernel)) (Block.ok.part holds6_2 0 1184 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_1 1564 1338)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 1564 1338 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 149 1415)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 149 1415 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1867 1428) (Block.part data6_1 0 149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1867 1428 (by decide +kernel)) (Block.ok.part holds6_1 0 149 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1867 (by decide +kernel))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.part data5_7 955 2984)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_7 955 2984 (by decide +kernel))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_6 2172 1766) (Block.part data5_7 0 955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2172 1766 (by decide +kernel)) (Block.ok.part holds5_7 0 955 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_5 3450 488) (Block.part data5_6 0 2172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3450 488 (by decide +kernel)) (Block.ok.part holds5_6 0 2172 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.part data5_5 788 2662)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 788 2662 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_4 2324 1614) (Block.part data5_5 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2324 1614 (by decide +kernel)) (Block.ok.part holds5_5 0 788 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_4 252 2072)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 252 2072 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_3 2134 1805) (Block.part data5_4 0 252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2134 1805 (by decide +kernel)) (Block.ok.part holds5_4 0 252 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_3 235 1899)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 235 1899 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_2 2458 1480) (Block.part data5_3 0 235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2458 1480 (by decide +kernel)) (Block.ok.part holds5_3 0 235 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_2 655 1803)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 655 1803 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 2544 1394) (Block.part data5_2 0 655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2544 1394 (by decide +kernel)) (Block.ok.part holds5_2 0 655 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 438 2106)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 438 2106 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2266 1672) (Block.part data5_1 0 438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2266 1672 (by decide +kernel)) (Block.ok.part holds5_1 0 438 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2266)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2266 (by decide +kernel))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_12 3634 137) data4_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 3634 137 (by decide +kernel)) holds4_13)

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_11 3658 113) (Block.part data4_12 0 3634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 3658 113 (by decide +kernel)) (Block.ok.part holds4_12 0 3634 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_11 12 3646)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_11 12 3646 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_10 211 3560) (Block.part data4_11 0 12))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 211 3560 (by decide +kernel)) (Block.ok.part holds4_11 0 12 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_9 482 3289) (Block.part data4_10 0 211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 482 3289 (by decide +kernel)) (Block.ok.part holds4_10 0 211 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 836 2935) (Block.part data4_9 0 482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 836 2935 (by decide +kernel)) (Block.ok.part holds4_9 0 482 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 1210 2561) (Block.part data4_8 0 836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1210 2561 (by decide +kernel)) (Block.ok.part holds4_8 0 836 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 1821 1950) (Block.part data4_7 0 1210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1821 1950 (by decide +kernel)) (Block.ok.part holds4_7 0 1210 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 2411 1360) (Block.part data4_6 0 1821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2411 1360 (by decide +kernel)) (Block.ok.part holds4_6 0 1821 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 3235 536) (Block.part data4_5 0 2411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3235 536 (by decide +kernel)) (Block.ok.part holds4_5 0 2411 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_4 323 2912)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 323 2912 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 1123 2648) (Block.part data4_4 0 323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1123 2648 (by decide +kernel)) (Block.ok.part holds4_4 0 323 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1772 1999) (Block.part data4_3 0 1123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1772 1999 (by decide +kernel)) (Block.ok.part holds4_3 0 1123 (by decide +kernel)))
