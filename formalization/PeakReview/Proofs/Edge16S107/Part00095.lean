module

public import PeakReview.Proofs.Edge16S107.Part00088

/-! Terminal root 16. The kernel checks every transition on 162,108 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_16 1379 2518) (Block.part data14_17 0 2496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 1379 2518 (by decide +kernel)) (Block.ok.part holds14_17 0 2496 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_15 176 3720) (Block.part data14_16 0 1379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 176 3720 (by decide +kernel)) (Block.ok.part holds14_16 0 1379 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 2907 989) (Block.add data14_14 (Block.part data14_15 0 176)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 2907 989 (by decide +kernel)) (Block.ok.add holds14_14 (Block.ok.part holds14_15 0 176 (by decide +kernel))))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 1781 2115) (Block.part data14_13 0 2907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 1781 2115 (by decide +kernel)) (Block.ok.part holds14_13 0 2907 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_11 596 3301) (Block.part data14_12 0 1781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 596 3301 (by decide +kernel)) (Block.ok.part holds14_12 0 1781 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 3122 775) (Block.add data14_10 (Block.part data14_11 0 596)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 3122 775 (by decide +kernel)) (Block.ok.add holds14_10 (Block.ok.part holds14_11 0 596 (by decide +kernel))))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 1686 2210) (Block.part data14_9 0 3122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1686 2210 (by decide +kernel)) (Block.ok.part holds14_9 0 3122 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_7 198 3699) (Block.part data14_8 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 198 3699 (by decide +kernel)) (Block.ok.part holds14_8 0 1686 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 2532 1364) (Block.add data14_6 (Block.part data14_7 0 198)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 2532 1364 (by decide +kernel)) (Block.ok.add holds14_6 (Block.ok.part holds14_7 0 198 (by decide +kernel))))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 956 2941) (Block.part data14_5 0 2532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 956 2941 (by decide +kernel)) (Block.ok.part holds14_5 0 2532 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 3245 652) (Block.add data14_3 (Block.part data14_4 0 956)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 3245 652 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 956 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1673 2223) (Block.part data14_2 0 3245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1673 2223 (by decide +kernel)) (Block.ok.part holds14_2 0 3245 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1673 (by decide +kernel)))

theorem holds12_16 : Block.ok 16 data12_16 :=
  Block.pass (b := (Block.part data13_17 15 3952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_17 15 3952 (by decide +kernel))

theorem holds12_15 : Block.ok 16 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_15 3841 125) (Block.add data13_16 (Block.part data13_17 0 15)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 3841 125 (by decide +kernel)) (Block.ok.add holds13_16 (Block.ok.part holds13_17 0 15 (by decide +kernel))))

theorem holds12_14 : Block.ok 16 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_14 3734 233) (Block.part data13_15 0 3841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 3734 233 (by decide +kernel)) (Block.ok.part holds13_15 0 3841 (by decide +kernel)))

theorem holds12_13 : Block.ok 16 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_13 3550 417) (Block.part data13_14 0 3734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 3550 417 (by decide +kernel)) (Block.ok.part holds13_14 0 3734 (by decide +kernel)))

theorem holds12_12 : Block.ok 16 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_12 3441 525) (Block.part data13_13 0 3550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 3441 525 (by decide +kernel)) (Block.ok.part holds13_13 0 3550 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_11 3305 662) (Block.part data13_12 0 3441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 3305 662 (by decide +kernel)) (Block.ok.part holds13_12 0 3441 (by decide +kernel)))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_10 3357 609) (Block.part data13_11 0 3305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 3357 609 (by decide +kernel)) (Block.ok.part holds13_11 0 3305 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_9 3408 559) (Block.part data13_10 0 3357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 3408 559 (by decide +kernel)) (Block.ok.part holds13_10 0 3357 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_8 3448 519) (Block.part data13_9 0 3408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3448 519 (by decide +kernel)) (Block.ok.part holds13_9 0 3408 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 3445 521) (Block.part data13_8 0 3448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 3445 521 (by decide +kernel)) (Block.ok.part holds13_8 0 3448 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 3322 645) (Block.part data13_7 0 3445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 3322 645 (by decide +kernel)) (Block.ok.part holds13_7 0 3445 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 3120 846) (Block.part data13_6 0 3322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3120 846 (by decide +kernel)) (Block.ok.part holds13_6 0 3322 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2708 1259) (Block.part data13_5 0 3120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2708 1259 (by decide +kernel)) (Block.ok.part holds13_5 0 3120 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2135 1832) (Block.part data13_4 0 2708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2135 1832 (by decide +kernel)) (Block.ok.part holds13_4 0 2708 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1533 2433) (Block.part data13_3 0 2135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1533 2433 (by decide +kernel)) (Block.ok.part holds13_3 0 2135 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 766 3201) (Block.part data13_2 0 1533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 766 3201 (by decide +kernel)) (Block.ok.part holds13_2 0 1533 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 766 (by decide +kernel)))

theorem holds11_14 : Block.ok 16 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_15 3707 110) data12_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 3707 110 (by decide +kernel)) holds12_16)

theorem holds11_13 : Block.ok 16 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_14 3514 303) (Block.part data12_15 0 3707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 3514 303 (by decide +kernel)) (Block.ok.part holds12_15 0 3707 (by decide +kernel)))

theorem holds11_12 : Block.ok 16 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_13 3248 569) (Block.part data12_14 0 3514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 3248 569 (by decide +kernel)) (Block.ok.part holds12_14 0 3514 (by decide +kernel)))

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_12 2933 884) (Block.part data12_13 0 3248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 2933 884 (by decide +kernel)) (Block.ok.part holds12_13 0 3248 (by decide +kernel)))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_11 2538 1280) (Block.part data12_12 0 2933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 2538 1280 (by decide +kernel)) (Block.ok.part holds12_12 0 2933 (by decide +kernel)))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_10 1992 1825) (Block.part data12_11 0 2538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 1992 1825 (by decide +kernel)) (Block.ok.part holds12_11 0 2538 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_9 1414 2403) (Block.part data12_10 0 1992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 1414 2403 (by decide +kernel)) (Block.ok.part holds12_10 0 1992 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_8 828 2989) (Block.part data12_9 0 1414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 828 2989 (by decide +kernel)) (Block.ok.part holds12_9 0 1414 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_7 207 3610) (Block.part data12_8 0 828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 207 3610 (by decide +kernel)) (Block.ok.part holds12_8 0 828 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 3435 383) (Block.add data12_6 (Block.part data12_7 0 207)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 3435 383 (by decide +kernel)) (Block.ok.add holds12_6 (Block.ok.part holds12_7 0 207 (by decide +kernel))))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 2854 963) (Block.part data12_5 0 3435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 2854 963 (by decide +kernel)) (Block.ok.part holds12_5 0 3435 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 2271 1546) (Block.part data12_4 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2271 1546 (by decide +kernel)) (Block.ok.part holds12_4 0 2854 (by decide +kernel)))
