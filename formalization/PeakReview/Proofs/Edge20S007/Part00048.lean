module

public import PeakReview.Proofs.Edge20S007.Part00041

/-! Terminal root 20. The kernel checks every transition on 166,521 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_13 946 3007) (Block.part data17_14 0 1374))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 946 3007 (by decide +kernel)) (Block.ok.part holds17_14 0 1374 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 629 3325) (Block.part data17_13 0 946))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 629 3325 (by decide +kernel)) (Block.ok.part holds17_13 0 946 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 379 3575) (Block.part data17_12 0 629))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 379 3575 (by decide +kernel)) (Block.ok.part holds17_12 0 629 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 128 3826) (Block.part data17_11 0 379))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 128 3826 (by decide +kernel)) (Block.ok.part holds17_11 0 379 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_8 3728 226) (Block.add data17_9 (Block.part data17_10 0 128)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3728 226 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 128 (by decide +kernel))))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_7 3236 718) (Block.part data17_8 0 3728))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3236 718 (by decide +kernel)) (Block.ok.part holds17_8 0 3728 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 2711 1242) (Block.part data17_7 0 3236))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2711 1242 (by decide +kernel)) (Block.ok.part holds17_7 0 3236 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 2053 1901) (Block.part data17_6 0 2711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2053 1901 (by decide +kernel)) (Block.ok.part holds17_6 0 2711 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 1532 2422) (Block.part data17_5 0 2053))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1532 2422 (by decide +kernel)) (Block.ok.part holds17_5 0 2053 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 1131 2823) (Block.part data17_4 0 1532))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1131 2823 (by decide +kernel)) (Block.ok.part holds17_4 0 1532 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 867 3087) (Block.part data17_3 0 1131))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 867 3087 (by decide +kernel)) (Block.ok.part holds17_3 0 1131 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 440 3514) (Block.part data17_2 0 867))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 440 3514 (by decide +kernel)) (Block.ok.part holds17_2 0 867 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 440))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 440 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_23 3479 520) data16_24)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 3479 520 (by decide +kernel)) holds16_24)

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_22 3138 862) (Block.part data16_23 0 3479))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 3138 862 (by decide +kernel)) (Block.ok.part holds16_23 0 3479 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_21 2832 1167) (Block.part data16_22 0 3138))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 2832 1167 (by decide +kernel)) (Block.ok.part holds16_22 0 3138 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_20 2436 1563) (Block.part data16_21 0 2832))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 2436 1563 (by decide +kernel)) (Block.ok.part holds16_21 0 2832 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_19 1902 2098) (Block.part data16_20 0 2436))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 1902 2098 (by decide +kernel)) (Block.ok.part holds16_20 0 2436 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_18 1350 2649) (Block.part data16_19 0 1902))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 1350 2649 (by decide +kernel)) (Block.ok.part holds16_19 0 1902 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_17 686 3314) (Block.part data16_18 0 1350))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 686 3314 (by decide +kernel)) (Block.ok.part holds16_18 0 1350 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_15 3988 11) (Block.add data16_16 (Block.part data16_17 0 686)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3988 11 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 686 (by decide +kernel))))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_14 3322 678) (Block.part data16_15 0 3988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3322 678 (by decide +kernel)) (Block.ok.part holds16_15 0 3988 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_13 2873 1126) (Block.part data16_14 0 3322))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2873 1126 (by decide +kernel)) (Block.ok.part holds16_14 0 3322 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_12 2348 1652) (Block.part data16_13 0 2873))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2348 1652 (by decide +kernel)) (Block.ok.part holds16_13 0 2873 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_11 1734 2265) (Block.part data16_12 0 2348))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1734 2265 (by decide +kernel)) (Block.ok.part holds16_12 0 2348 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 1232 2767) (Block.part data16_11 0 1734))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1232 2767 (by decide +kernel)) (Block.ok.part holds16_11 0 1734 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 624 3376) (Block.part data16_10 0 1232))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 624 3376 (by decide +kernel)) (Block.ok.part holds16_10 0 1232 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 3916 84) (Block.add data16_8 (Block.part data16_9 0 624)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3916 84 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 624 (by decide +kernel))))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 3264 735) (Block.part data16_7 0 3916))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3264 735 (by decide +kernel)) (Block.ok.part holds16_7 0 3916 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 2668 1331) (Block.part data16_6 0 3264))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2668 1331 (by decide +kernel)) (Block.ok.part holds16_6 0 3264 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 2042 1958) (Block.part data16_5 0 2668))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 2042 1958 (by decide +kernel)) (Block.ok.part holds16_5 0 2668 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1474 2525) (Block.part data16_4 0 2042))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1474 2525 (by decide +kernel)) (Block.ok.part holds16_4 0 2042 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 948 3052) (Block.part data16_3 0 1474))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 948 3052 (by decide +kernel)) (Block.ok.part holds16_3 0 1474 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 444 3555) (Block.part data16_2 0 948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 444 3555 (by decide +kernel)) (Block.ok.part holds16_2 0 948 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 444))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 444 (by decide +kernel)))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_20 3156 778) data15_21)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 3156 778 (by decide +kernel)) holds15_21)

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_19 2527 1407) (Block.part data15_20 0 3156))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2527 1407 (by decide +kernel)) (Block.ok.part holds15_20 0 3156 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_18 1716 2218) (Block.part data15_19 0 2527))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 1716 2218 (by decide +kernel)) (Block.ok.part holds15_19 0 2527 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_17 735 3199) (Block.part data15_18 0 1716))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 735 3199 (by decide +kernel)) (Block.ok.part holds15_18 0 1716 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_15 3726 208) (Block.add data15_16 (Block.part data15_17 0 735)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 3726 208 (by decide +kernel)) (Block.ok.add holds15_16 (Block.ok.part holds15_17 0 735 (by decide +kernel))))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 2633 1302) (Block.part data15_15 0 3726))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 2633 1302 (by decide +kernel)) (Block.ok.part holds15_15 0 3726 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 1512 2422) (Block.part data15_14 0 2633))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 1512 2422 (by decide +kernel)) (Block.ok.part holds15_14 0 2633 (by decide +kernel)))
