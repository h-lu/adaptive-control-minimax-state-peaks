module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S003.Data

/-! Terminal root 16. The kernel checks every transition on 165,620 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S003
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

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_0 2284 1299)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 2284 1299 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1029 1255)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1029 1255 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1029)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1029 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_2 1665 1738)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 1665 1738 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 289 1376)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 289 1376 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 1991 1412) (Block.part data11_2 0 289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 1991 1412 (by decide +kernel)) (Block.ok.part holds11_2 0 289 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 138 1853)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 138 1853 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 1967 1435) (Block.part data11_1 0 138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 1967 1435 (by decide +kernel)) (Block.ok.part holds11_1 0 138 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1967)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1967 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.part data10_5 1957 2048)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 1957 2048 (by decide +kernel))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_5 248 1709)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 248 1709 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_4 2714 1291) (Block.part data10_5 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2714 1291 (by decide +kernel)) (Block.ok.part holds10_5 0 248 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_4 975 1739)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 975 1739 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_3 3073 932) (Block.part data10_4 0 975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3073 932 (by decide +kernel)) (Block.ok.part holds10_4 0 975 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 946 2127)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 946 2127 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 2699 1306) (Block.part data10_3 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2699 1306 (by decide +kernel)) (Block.ok.part holds10_3 0 946 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_2 446 2253)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 446 2253 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 2277 1728) (Block.part data10_2 0 446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2277 1728 (by decide +kernel)) (Block.ok.part holds10_2 0 446 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 242 2035)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 242 2035 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2202 1802) (Block.part data10_1 0 242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2202 1802 (by decide +kernel)) (Block.ok.part holds10_1 0 242 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2202)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2202 (by decide +kernel))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.part data9_11 992 2857)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_11 992 2857 (by decide +kernel))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_10 2299 1550) (Block.part data9_11 0 992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 2299 1550 (by decide +kernel)) (Block.ok.part holds9_11 0 992 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_9 3678 170) (Block.part data9_10 0 2299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3678 170 (by decide +kernel)) (Block.ok.part holds9_10 0 2299 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_9 1276 2402)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 1276 2402 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 2542 1307) (Block.part data9_9 0 1276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 2542 1307 (by decide +kernel)) (Block.ok.part holds9_9 0 1276 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_7 3671 177) (Block.part data9_8 0 2542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 3671 177 (by decide +kernel)) (Block.ok.part holds9_8 0 2542 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_7 1000 2671)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 1000 2671 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 2072 1777) (Block.part data9_7 0 1000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2072 1777 (by decide +kernel)) (Block.ok.part holds9_7 0 1000 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 3099 750) (Block.part data9_6 0 2072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3099 750 (by decide +kernel)) (Block.ok.part holds9_6 0 2072 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_5 402 2697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 402 2697 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 1283 2565) (Block.part data9_5 0 402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1283 2565 (by decide +kernel)) (Block.ok.part holds9_5 0 402 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 2322 1527) (Block.part data9_4 0 1283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2322 1527 (by decide +kernel)) (Block.ok.part holds9_4 0 1283 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 3487 361) (Block.part data9_3 0 2322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 3487 361 (by decide +kernel)) (Block.ok.part holds9_3 0 2322 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_2 876 2611)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 876 2611 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 2058 1791) (Block.part data9_2 0 876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2058 1791 (by decide +kernel)) (Block.ok.part holds9_2 0 876 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2995 853) (Block.part data9_1 0 2058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2995 853 (by decide +kernel)) (Block.ok.part holds9_1 0 2058 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2995)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2995 (by decide +kernel))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.part data8_16 484 3524)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_16 484 3524 (by decide +kernel))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_15 1167 2841) (Block.part data8_16 0 484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 1167 2841 (by decide +kernel)) (Block.ok.part holds8_16 0 484 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_14 2109 1899) (Block.part data8_15 0 1167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2109 1899 (by decide +kernel)) (Block.ok.part holds8_15 0 1167 (by decide +kernel)))
