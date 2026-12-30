module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S010.Data

/-! Terminal root 16. The kernel checks every transition on 162,136 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S010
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

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.part data16_0 332 346)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 332 346 (by decide +kernel))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 332)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 332 (by decide +kernel))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.part data15_1 489 1913)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 489 1913 (by decide +kernel))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_0 1231 1170) (Block.part data15_1 0 489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_0 1231 1170 (by decide +kernel)) (Block.ok.part holds15_1 0 489 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.part data15_0 0 1231)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_0 0 1231 (by decide +kernel))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.part data14_2 860 2790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_2 860 2790 (by decide +kernel))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_1 1614 2036) (Block.part data14_2 0 860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1614 2036 (by decide +kernel)) (Block.ok.part holds14_2 0 860 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_0 2334 1316) (Block.part data14_1 0 1614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_0 2334 1316 (by decide +kernel)) (Block.ok.part holds14_1 0 1614 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 2334)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 2334 (by decide +kernel))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.part data13_3 1992 1826)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_3 1992 1826 (by decide +kernel))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_2 3398 419) (Block.part data13_3 0 1992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 3398 419 (by decide +kernel)) (Block.ok.part holds13_3 0 1992 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.part data13_2 1480 1918)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_2 1480 1918 (by decide +kernel))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_1 3109 708) (Block.part data13_2 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 3109 708 (by decide +kernel)) (Block.ok.part holds13_2 0 1480 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_1 968 2141)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 968 2141 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 2524 1293) (Block.part data13_1 0 968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 2524 1293 (by decide +kernel)) (Block.ok.part holds13_1 0 968 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 2524)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 2524 (by decide +kernel))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.part data12_6 1340 2390)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_6 1340 2390 (by decide +kernel))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_5 2735 994) (Block.part data12_6 0 1340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 2735 994 (by decide +kernel)) (Block.ok.part holds12_6 0 1340 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.part data12_5 337 2398)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_5 337 2398 (by decide +kernel))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_4 1379 2350) (Block.part data12_5 0 337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1379 2350 (by decide +kernel)) (Block.ok.part holds12_5 0 337 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_3 2538 1192) (Block.part data12_4 0 1379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2538 1192 (by decide +kernel)) (Block.ok.part holds12_4 0 1379 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.part data12_3 255 2283)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_3 255 2283 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_2 1845 1884) (Block.part data12_3 0 255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1845 1884 (by decide +kernel)) (Block.ok.part holds12_3 0 255 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 3208 521) (Block.part data12_2 0 1845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 3208 521 (by decide +kernel)) (Block.ok.part holds12_2 0 1845 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 671 2537)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 671 2537 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2246 1483) (Block.part data12_1 0 671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2246 1483 (by decide +kernel)) (Block.ok.part holds12_1 0 671 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2246)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2246 (by decide +kernel))

theorem holds10_17 : Block.ok 16 data10_17 :=
  Block.pass (b := (Block.part data11_10 1814 2124)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_10 1814 2124 (by decide +kernel))

theorem holds10_16 : Block.ok 16 data10_16 :=
  Block.pass (b := (Block.add (Block.part data11_9 3658 280) (Block.part data11_10 0 1814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 3658 280 (by decide +kernel)) (Block.ok.part holds11_10 0 1814 (by decide +kernel)))

theorem holds10_15 : Block.ok 16 data10_15 :=
  Block.pass (b := (Block.part data11_9 1558 2100)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_9 1558 2100 (by decide +kernel))

theorem holds10_14 : Block.ok 16 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_8 3311 627) (Block.part data11_9 0 1558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3311 627 (by decide +kernel)) (Block.ok.part holds11_9 0 1558 (by decide +kernel)))

theorem holds10_13 : Block.ok 16 data10_13 :=
  Block.pass (b := (Block.part data11_8 765 2546)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_8 765 2546 (by decide +kernel))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_7 1914 2024) (Block.part data11_8 0 765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 1914 2024 (by decide +kernel)) (Block.ok.part holds11_8 0 765 (by decide +kernel)))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_6 3040 898) (Block.part data11_7 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3040 898 (by decide +kernel)) (Block.ok.part holds11_7 0 1914 (by decide +kernel)))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.part data11_6 427 2613)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_6 427 2613 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_5 1710 2228) (Block.part data11_6 0 427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 1710 2228 (by decide +kernel)) (Block.ok.part holds11_6 0 427 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_4 3223 715) (Block.part data11_5 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3223 715 (by decide +kernel)) (Block.ok.part holds11_5 0 1710 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.part data11_4 753 2470)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 753 2470 (by decide +kernel))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_3 2317 1621) (Block.part data11_4 0 753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2317 1621 (by decide +kernel)) (Block.ok.part holds11_4 0 753 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_2 3614 324) (Block.part data11_3 0 2317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3614 324 (by decide +kernel)) (Block.ok.part holds11_3 0 2317 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 1081 2533)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 1081 2533 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 2815 1123) (Block.part data11_2 0 1081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2815 1123 (by decide +kernel)) (Block.ok.part holds11_2 0 1081 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 535 2280)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 535 2280 (by decide +kernel))
