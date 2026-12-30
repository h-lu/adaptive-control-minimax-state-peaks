module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S101S010.Data

/-! Terminal root 16. The kernel checks every transition on 161,350 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := data17_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds17_0

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.part data15_0 1984 1655)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 1984 1655 (by decide +kernel))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.part data15_0 490 1494)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 490 1494 (by decide +kernel))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 490)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 490 (by decide +kernel))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.part data14_2 347 2501)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_2 347 2501 (by decide +kernel))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_1 643 2205) (Block.part data14_2 0 347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 643 2205 (by decide +kernel)) (Block.ok.part holds14_2 0 347 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 1231 1616) (Block.part data14_1 0 643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 1231 1616 (by decide +kernel)) (Block.ok.part holds14_1 0 643 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 1231)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 1231 (by decide +kernel))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.part data13_3 248 2786)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_3 248 2786 (by decide +kernel))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_2 585 2449) (Block.part data13_3 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 585 2449 (by decide +kernel)) (Block.ok.part holds13_3 0 248 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_1 787 2247) (Block.part data13_2 0 585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 787 2247 (by decide +kernel)) (Block.ok.part holds13_2 0 585 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 2036 998) (Block.part data13_1 0 787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 2036 998 (by decide +kernel)) (Block.ok.part holds13_1 0 787 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2036)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2036 (by decide +kernel))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.part data12_4 596 3215)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_4 596 3215 (by decide +kernel))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_3 1355 2456) (Block.part data12_4 0 596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 1355 2456 (by decide +kernel)) (Block.ok.part holds12_4 0 596 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_2 1998 1812) (Block.part data12_3 0 1355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1998 1812 (by decide +kernel)) (Block.ok.part holds12_3 0 1355 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 2729 1082) (Block.part data12_2 0 1998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2729 1082 (by decide +kernel)) (Block.ok.part holds12_2 0 1998 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 674 2055)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 674 2055 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2086 1724) (Block.part data12_1 0 674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2086 1724 (by decide +kernel)) (Block.ok.part holds12_1 0 674 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2086)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2086 (by decide +kernel))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.part data11_6 466 3105)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_6 466 3105 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_5 1265 2305) (Block.part data11_6 0 466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 1265 2305 (by decide +kernel)) (Block.ok.part holds11_6 0 466 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_4 2032 1538) (Block.part data11_5 0 1265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2032 1538 (by decide +kernel)) (Block.ok.part holds11_5 0 1265 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_3 2867 703) (Block.part data11_4 0 2032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2867 703 (by decide +kernel)) (Block.ok.part holds11_4 0 2032 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_3 374 2493)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 374 2493 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_2 1580 1990) (Block.part data11_3 0 374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1580 1990 (by decide +kernel)) (Block.ok.part holds11_3 0 374 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 95 1485)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 95 1485 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 1606 1964) (Block.part data11_2 0 95))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 1606 1964 (by decide +kernel)) (Block.ok.part holds11_2 0 95 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_0 3024 546) (Block.part data11_1 0 1606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3024 546 (by decide +kernel)) (Block.ok.part holds11_1 0 1606 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1206 1818)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1206 1818 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1206)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1206 (by decide +kernel))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.part data10_10 1329 2610)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 1329 2610 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_9 2561 1378) (Block.part data10_10 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 2561 1378 (by decide +kernel)) (Block.ok.part holds10_10 0 1329 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_9 233 2328)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 233 2328 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_8 1895 2044) (Block.part data10_9 0 233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 1895 2044 (by decide +kernel)) (Block.ok.part holds10_9 0 233 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_7 3415 524) (Block.part data10_8 0 1895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3415 524 (by decide +kernel)) (Block.ok.part holds10_8 0 1895 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.part data10_7 1134 2281)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 1134 2281 (by decide +kernel))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_6 2965 974) (Block.part data10_7 0 1134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2965 974 (by decide +kernel)) (Block.ok.part holds10_7 0 1134 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_6 864 2101)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 864 2101 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_5 2586 1352) (Block.part data10_6 0 864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2586 1352 (by decide +kernel)) (Block.ok.part holds10_6 0 864 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_5 295 2291)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 295 2291 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_4 2393 1546) (Block.part data10_5 0 295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2393 1546 (by decide +kernel)) (Block.ok.part holds10_5 0 295 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_4 673 1720)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 673 1720 (by decide +kernel))
