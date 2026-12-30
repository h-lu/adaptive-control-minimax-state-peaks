module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107S008.Data

/-! Terminal root 16. The kernel checks every transition on 163,097 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds16_0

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
  Block.pass (b := (Block.part data12_0 2701 1228)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 2701 1228 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1193 1508)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1193 1508 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1193)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1193 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 1129 1744)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 1129 1744 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 1996 877) (Block.part data11_2 0 1129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 1996 877 (by decide +kernel)) (Block.ok.part holds11_2 0 1129 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 98 1898)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 98 1898 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 1625 1248) (Block.part data11_1 0 98))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 1625 1248 (by decide +kernel)) (Block.ok.part holds11_1 0 98 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1625)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1625 (by decide +kernel))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_4 2135 1563)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 2135 1563 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_4 426 1709)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 426 1709 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_3 2276 1421) (Block.part data10_4 0 426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2276 1421 (by decide +kernel)) (Block.ok.part holds10_4 0 426 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_3 265 2011)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 265 2011 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_2 2146 1551) (Block.part data10_3 0 265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2146 1551 (by decide +kernel)) (Block.ok.part holds10_3 0 265 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_2 322 1824)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 322 1824 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 2317 1380) (Block.part data10_2 0 322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2317 1380 (by decide +kernel)) (Block.ok.part holds10_2 0 322 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 927 1390)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 927 1390 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3321 376) (Block.part data10_1 0 927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3321 376 (by decide +kernel)) (Block.ok.part holds10_1 0 927 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1798 1523)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1798 1523 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1798 (by decide +kernel))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.part data9_10 1711 2015)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 1711 2015 (by decide +kernel))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_9 3386 339) (Block.part data9_10 0 1711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3386 339 (by decide +kernel)) (Block.ok.part holds9_10 0 1711 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.part data9_9 1324 2062)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 1324 2062 (by decide +kernel))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_8 2987 739) (Block.part data9_9 0 1324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 2987 739 (by decide +kernel)) (Block.ok.part holds9_9 0 1324 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.part data9_8 838 2149)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 838 2149 (by decide +kernel))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_7 2425 1300) (Block.part data9_8 0 838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2425 1300 (by decide +kernel)) (Block.ok.part holds9_8 0 838 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.part data9_7 308 2117)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 308 2117 (by decide +kernel))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_6 2128 1598) (Block.part data9_7 0 308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2128 1598 (by decide +kernel)) (Block.ok.part holds9_7 0 308 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_6 382 1746)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 382 1746 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_5 2317 1408) (Block.part data9_6 0 382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2317 1408 (by decide +kernel)) (Block.ok.part holds9_6 0 382 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_5 422 1895)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 422 1895 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_4 2281 1445) (Block.part data9_5 0 422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2281 1445 (by decide +kernel)) (Block.ok.part holds9_5 0 422 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_4 354 1927)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 354 1927 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_3 2248 1477) (Block.part data9_4 0 354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2248 1477 (by decide +kernel)) (Block.ok.part holds9_4 0 354 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_3 480 1768)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 480 1768 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_2 2463 1263) (Block.part data9_3 0 480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2463 1263 (by decide +kernel)) (Block.ok.part holds9_3 0 480 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_2 574 1889)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 574 1889 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 2383 1342) (Block.part data9_2 0 574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2383 1342 (by decide +kernel)) (Block.ok.part holds9_2 0 574 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 408 1975)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 408 1975 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2106 1619) (Block.part data9_1 0 408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2106 1619 (by decide +kernel)) (Block.ok.part holds9_1 0 408 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2106)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2106 (by decide +kernel))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.part data8_20 528 3488)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_20 528 3488 (by decide +kernel))
