module

public import PeakReview.Proofs.Edge16S021.Part00069

/-! Terminal root 16. The kernel checks every transition on 166,648 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 1900 2125) (Block.part data18_4 0 2335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1900 2125 (by decide +kernel)) (Block.ok.part holds18_4 0 2335 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1377 2647) (Block.part data18_3 0 1900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1377 2647 (by decide +kernel)) (Block.ok.part holds18_3 0 1900 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 797 3228) (Block.part data18_2 0 1377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 797 3228 (by decide +kernel)) (Block.ok.part holds18_2 0 1377 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 797 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_32 2379 1546) data17_33)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 2379 1546 (by decide +kernel)) holds17_33)

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_31 917 3008) (Block.part data17_32 0 2379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 917 3008 (by decide +kernel)) (Block.ok.part holds17_32 0 2379 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_29 3290 635) (Block.add data17_30 (Block.part data17_31 0 917)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 3290 635 (by decide +kernel)) (Block.ok.add holds17_30 (Block.ok.part holds17_31 0 917 (by decide +kernel))))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 1791 2134) (Block.part data17_29 0 3290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 1791 2134 (by decide +kernel)) (Block.ok.part holds17_29 0 3290 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 315 3610) (Block.part data17_28 0 1791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 315 3610 (by decide +kernel)) (Block.ok.part holds17_28 0 1791 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_25 2873 1052) (Block.add data17_26 (Block.part data17_27 0 315)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 2873 1052 (by decide +kernel)) (Block.ok.add holds17_26 (Block.ok.part holds17_27 0 315 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_24 1514 2411) (Block.part data17_25 0 2873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 1514 2411 (by decide +kernel)) (Block.ok.part holds17_25 0 2873 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 240 3685) (Block.part data17_24 0 1514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 240 3685 (by decide +kernel)) (Block.ok.part holds17_24 0 1514 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 2827 1098) (Block.add data17_22 (Block.part data17_23 0 240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 2827 1098 (by decide +kernel)) (Block.ok.add holds17_22 (Block.ok.part holds17_23 0 240 (by decide +kernel))))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 1505 2420) (Block.part data17_21 0 2827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 1505 2420 (by decide +kernel)) (Block.ok.part holds17_21 0 2827 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 145 3780) (Block.part data17_20 0 1505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 145 3780 (by decide +kernel)) (Block.ok.part holds17_20 0 1505 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 2716 1208) (Block.add data17_18 (Block.part data17_19 0 145)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 2716 1208 (by decide +kernel)) (Block.ok.add holds17_18 (Block.ok.part holds17_19 0 145 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 1550 2375) (Block.part data17_17 0 2716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1550 2375 (by decide +kernel)) (Block.ok.part holds17_17 0 2716 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 298 3627) (Block.part data17_16 0 1550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 298 3627 (by decide +kernel)) (Block.ok.part holds17_16 0 1550 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 2970 955) (Block.add data17_14 (Block.part data17_15 0 298)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 2970 955 (by decide +kernel)) (Block.ok.add holds17_14 (Block.ok.part holds17_15 0 298 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 1851 2074) (Block.part data17_13 0 2970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 1851 2074 (by decide +kernel)) (Block.ok.part holds17_13 0 2970 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 759 3166) (Block.part data17_12 0 1851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 759 3166 (by decide +kernel)) (Block.ok.part holds17_12 0 1851 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 3704 221) (Block.add data17_10 (Block.part data17_11 0 759)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3704 221 (by decide +kernel)) (Block.ok.add holds17_10 (Block.ok.part holds17_11 0 759 (by decide +kernel))))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 2630 1295) (Block.part data17_9 0 3704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2630 1295 (by decide +kernel)) (Block.ok.part holds17_9 0 3704 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 1625 2300) (Block.part data17_8 0 2630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1625 2300 (by decide +kernel)) (Block.ok.part holds17_8 0 2630 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 700 3225) (Block.part data17_7 0 1625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 700 3225 (by decide +kernel)) (Block.ok.part holds17_7 0 1625 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 3771 154) (Block.add data17_5 (Block.part data17_6 0 700)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3771 154 (by decide +kernel)) (Block.ok.add holds17_5 (Block.ok.part holds17_6 0 700 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3081 844) (Block.part data17_4 0 3771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3081 844 (by decide +kernel)) (Block.ok.part holds17_4 0 3771 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2191 1734) (Block.part data17_3 0 3081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2191 1734 (by decide +kernel)) (Block.ok.part holds17_3 0 3081 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1176 2749) (Block.part data17_2 0 2191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1176 2749 (by decide +kernel)) (Block.ok.part holds17_2 0 2191 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1176 (by decide +kernel)))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_24 2712 1316) data16_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2712 1316 (by decide +kernel)) holds16_25)

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_23 1434 2595) (Block.part data16_24 0 2712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 1434 2595 (by decide +kernel)) (Block.ok.part holds16_24 0 2712 (by decide +kernel)))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_22 55 3973) (Block.part data16_23 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 55 3973 (by decide +kernel)) (Block.ok.part holds16_23 0 1434 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_20 2544 1485) (Block.add data16_21 (Block.part data16_22 0 55)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 2544 1485 (by decide +kernel)) (Block.ok.add holds16_21 (Block.ok.part holds16_22 0 55 (by decide +kernel))))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_19 1293 2735) (Block.part data16_20 0 2544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 1293 2735 (by decide +kernel)) (Block.ok.part holds16_20 0 2544 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_17 3964 64) (Block.add data16_18 (Block.part data16_19 0 1293)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 3964 64 (by decide +kernel)) (Block.ok.add holds16_18 (Block.ok.part holds16_19 0 1293 (by decide +kernel))))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_16 2601 1427) (Block.part data16_17 0 3964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 2601 1427 (by decide +kernel)) (Block.ok.part holds16_17 0 3964 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 1338 2691) (Block.part data16_16 0 2601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 1338 2691 (by decide +kernel)) (Block.ok.part holds16_16 0 2601 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_13 3938 90) (Block.add data16_14 (Block.part data16_15 0 1338)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 3938 90 (by decide +kernel)) (Block.ok.add holds16_14 (Block.ok.part holds16_15 0 1338 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_12 2752 1277) (Block.part data16_13 0 3938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2752 1277 (by decide +kernel)) (Block.ok.part holds16_13 0 3938 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 1586 2442) (Block.part data16_12 0 2752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1586 2442 (by decide +kernel)) (Block.ok.part holds16_12 0 2752 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 437 3592) (Block.part data16_11 0 1586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 437 3592 (by decide +kernel)) (Block.ok.part holds16_11 0 1586 (by decide +kernel)))
