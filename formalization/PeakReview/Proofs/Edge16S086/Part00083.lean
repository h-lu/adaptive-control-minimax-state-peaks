module

public import PeakReview.Proofs.Edge16S086.Part00076

/-! Terminal root 16. The kernel checks every transition on 163,924 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_17 1088 2778) (Block.part data14_18 0 2045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 1088 2778 (by decide +kernel)) (Block.ok.part holds14_18 0 2045 (by decide +kernel)))

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_16 215 3652) (Block.part data14_17 0 1088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 215 3652 (by decide +kernel)) (Block.ok.part holds14_17 0 1088 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 3110 757) (Block.add data14_15 (Block.part data14_16 0 215)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 3110 757 (by decide +kernel)) (Block.ok.add holds14_15 (Block.ok.part holds14_16 0 215 (by decide +kernel))))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 1936 1930) (Block.part data14_14 0 3110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1936 1930 (by decide +kernel)) (Block.ok.part holds14_14 0 3110 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 752 3115) (Block.part data14_13 0 1936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 752 3115 (by decide +kernel)) (Block.ok.part holds14_13 0 1936 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 3380 487) (Block.add data14_11 (Block.part data14_12 0 752)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3380 487 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 752 (by decide +kernel))))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 2048 1818) (Block.part data14_10 0 3380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2048 1818 (by decide +kernel)) (Block.ok.part holds14_10 0 3380 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 690 3177) (Block.part data14_9 0 2048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 690 3177 (by decide +kernel)) (Block.ok.part holds14_9 0 2048 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 3173 694) (Block.add data14_7 (Block.part data14_8 0 690)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 3173 694 (by decide +kernel)) (Block.ok.add holds14_7 (Block.ok.part holds14_8 0 690 (by decide +kernel))))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 1820 2046) (Block.part data14_6 0 3173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 1820 2046 (by decide +kernel)) (Block.ok.part holds14_6 0 3173 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 362 3505) (Block.part data14_5 0 1820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 362 3505 (by decide +kernel)) (Block.ok.part holds14_5 0 1820 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2774 1093) (Block.add data14_3 (Block.part data14_4 0 362)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2774 1093 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 362 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1367 2499) (Block.part data14_2 0 2774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1367 2499 (by decide +kernel)) (Block.ok.part holds14_2 0 2774 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1367 (by decide +kernel)))

theorem holds12_13 : Block.ok 16 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_14 3586 398) data13_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 3586 398 (by decide +kernel)) holds13_15)

theorem holds12_12 : Block.ok 16 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_13 3124 859) (Block.part data13_14 0 3586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 3124 859 (by decide +kernel)) (Block.ok.part holds13_14 0 3586 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_12 2655 1329) (Block.part data13_13 0 3124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 2655 1329 (by decide +kernel)) (Block.ok.part holds13_13 0 3124 (by decide +kernel)))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_11 2292 1692) (Block.part data13_12 0 2655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 2292 1692 (by decide +kernel)) (Block.ok.part holds13_12 0 2655 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 1794 2189) (Block.part data13_11 0 2292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 1794 2189 (by decide +kernel)) (Block.ok.part holds13_11 0 2292 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 1231 2753) (Block.part data13_10 0 1794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 1231 2753 (by decide +kernel)) (Block.ok.part holds13_10 0 1794 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 724 3259) (Block.part data13_9 0 1231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 724 3259 (by decide +kernel)) (Block.ok.part holds13_9 0 1231 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 83 3901) (Block.part data13_8 0 724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 83 3901 (by decide +kernel)) (Block.ok.part holds13_8 0 724 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 3560 423) (Block.add data13_6 (Block.part data13_7 0 83)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3560 423 (by decide +kernel)) (Block.ok.add holds13_6 (Block.ok.part holds13_7 0 83 (by decide +kernel))))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2854 1130) (Block.part data13_5 0 3560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2854 1130 (by decide +kernel)) (Block.ok.part holds13_5 0 3560 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2177 1807) (Block.part data13_4 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2177 1807 (by decide +kernel)) (Block.ok.part holds13_4 0 2854 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1462 2521) (Block.part data13_3 0 2177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1462 2521 (by decide +kernel)) (Block.ok.part holds13_3 0 2177 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 723 3261) (Block.part data13_2 0 1462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 723 3261 (by decide +kernel)) (Block.ok.part holds13_2 0 1462 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 723 (by decide +kernel)))

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_12 3350 453) data12_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 3350 453 (by decide +kernel)) holds12_13)

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_11 2894 909) (Block.part data12_12 0 3350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 2894 909 (by decide +kernel)) (Block.ok.part holds12_12 0 3350 (by decide +kernel)))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_10 2330 1472) (Block.part data12_11 0 2894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 2330 1472 (by decide +kernel)) (Block.ok.part holds12_11 0 2894 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_9 1701 2102) (Block.part data12_10 0 2330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 1701 2102 (by decide +kernel)) (Block.ok.part holds12_10 0 2330 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_8 1118 2685) (Block.part data12_9 0 1701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1118 2685 (by decide +kernel)) (Block.ok.part holds12_9 0 1701 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_7 554 3248) (Block.part data12_8 0 1118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 554 3248 (by decide +kernel)) (Block.ok.part holds12_8 0 1118 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 3783 20) (Block.add data12_6 (Block.part data12_7 0 554)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 3783 20 (by decide +kernel)) (Block.ok.add holds12_6 (Block.ok.part holds12_7 0 554 (by decide +kernel))))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 3159 644) (Block.part data12_5 0 3783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 3159 644 (by decide +kernel)) (Block.ok.part holds12_5 0 3783 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 2516 1286) (Block.part data12_4 0 3159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2516 1286 (by decide +kernel)) (Block.ok.part holds12_4 0 3159 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 1764 2039) (Block.part data12_3 0 2516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1764 2039 (by decide +kernel)) (Block.ok.part holds12_3 0 2516 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 901 2902) (Block.part data12_2 0 1764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 901 2902 (by decide +kernel)) (Block.ok.part holds12_2 0 1764 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 901 (by decide +kernel)))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_10 3375 571) data11_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 3375 571 (by decide +kernel)) holds11_11)

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_9 2614 1332) (Block.part data11_10 0 3375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 2614 1332 (by decide +kernel)) (Block.ok.part holds11_10 0 3375 (by decide +kernel)))
