module

public import PeakReview.Proofs.Edge16S048.Part00076

/-! Terminal root 16. The kernel checks every transition on 163,156 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 2665 1267) (Block.part data17_7 0 3851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2665 1267 (by decide +kernel)) (Block.ok.part holds17_7 0 3851 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 1421 2512) (Block.part data17_6 0 2665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1421 2512 (by decide +kernel)) (Block.ok.part holds17_6 0 2665 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_4 136 3797) (Block.part data17_5 0 1421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 136 3797 (by decide +kernel)) (Block.ok.part holds17_5 0 1421 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2840 1093) (Block.add data17_3 (Block.part data17_4 0 136)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2840 1093 (by decide +kernel)) (Block.ok.add holds17_3 (Block.ok.part holds17_4 0 136 (by decide +kernel))))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1489 2444) (Block.part data17_2 0 2840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1489 2444 (by decide +kernel)) (Block.ok.part holds17_2 0 2840 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1489 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_24 2987 920) data16_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2987 920 (by decide +kernel)) holds16_25)

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_23 1861 2046) (Block.part data16_24 0 2987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 1861 2046 (by decide +kernel)) (Block.ok.part holds16_24 0 2987 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_22 605 3302) (Block.part data16_23 0 1861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 605 3302 (by decide +kernel)) (Block.ok.part holds16_23 0 1861 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_20 3116 791) (Block.add data16_21 (Block.part data16_22 0 605)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 3116 791 (by decide +kernel)) (Block.ok.add holds16_21 (Block.ok.part holds16_22 0 605 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_19 1747 2160) (Block.part data16_20 0 3116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 1747 2160 (by decide +kernel)) (Block.ok.part holds16_20 0 3116 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 189 3718) (Block.part data16_19 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 189 3718 (by decide +kernel)) (Block.ok.part holds16_19 0 1747 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 2450 1457) (Block.add data16_17 (Block.part data16_18 0 189)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 2450 1457 (by decide +kernel)) (Block.ok.add holds16_17 (Block.ok.part holds16_18 0 189 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 886 3021) (Block.part data16_16 0 2450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 886 3021 (by decide +kernel)) (Block.ok.part holds16_16 0 2450 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 3300 607) (Block.add data16_14 (Block.part data16_15 0 886)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 3300 607 (by decide +kernel)) (Block.ok.add holds16_14 (Block.ok.part holds16_15 0 886 (by decide +kernel))))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 1791 2117) (Block.part data16_13 0 3300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1791 2117 (by decide +kernel)) (Block.ok.part holds16_13 0 3300 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 183 3724) (Block.part data16_12 0 1791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 183 3724 (by decide +kernel)) (Block.ok.part holds16_12 0 1791 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 2759 1148) (Block.add data16_10 (Block.part data16_11 0 183)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 2759 1148 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 183 (by decide +kernel))))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 1281 2627) (Block.part data16_9 0 2759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1281 2627 (by decide +kernel)) (Block.ok.part holds16_9 0 2759 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 3659 248) (Block.add data16_7 (Block.part data16_8 0 1281)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3659 248 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 1281 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 2144 1763) (Block.part data16_6 0 3659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2144 1763 (by decide +kernel)) (Block.ok.part holds16_6 0 3659 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 697 3211) (Block.part data16_5 0 2144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 697 3211 (by decide +kernel)) (Block.ok.part holds16_5 0 2144 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3033 874) (Block.add data16_3 (Block.part data16_4 0 697)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3033 874 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 697 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1499 2408) (Block.part data16_2 0 3033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1499 2408 (by decide +kernel)) (Block.ok.part holds16_2 0 3033 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1499 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_17 3407 517) data15_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 3407 517 (by decide +kernel)) holds15_18)

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_16 2634 1290) (Block.part data15_17 0 3407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 2634 1290 (by decide +kernel)) (Block.ok.part holds15_17 0 3407 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_15 1800 2124) (Block.part data15_16 0 2634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 1800 2124 (by decide +kernel)) (Block.ok.part holds15_16 0 2634 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 927 2997) (Block.part data15_15 0 1800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 927 2997 (by decide +kernel)) (Block.ok.part holds15_15 0 1800 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 3745 179) (Block.add data15_13 (Block.part data15_14 0 927)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 3745 179 (by decide +kernel)) (Block.ok.add holds15_13 (Block.ok.part holds15_14 0 927 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 2584 1340) (Block.part data15_12 0 3745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 2584 1340 (by decide +kernel)) (Block.ok.part holds15_12 0 3745 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 1390 2534) (Block.part data15_11 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 1390 2534 (by decide +kernel)) (Block.ok.part holds15_11 0 2584 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 324 3600) (Block.part data15_10 0 1390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 324 3600 (by decide +kernel)) (Block.ok.part holds15_10 0 1390 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 3102 822) (Block.add data15_8 (Block.part data15_9 0 324)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 3102 822 (by decide +kernel)) (Block.ok.add holds15_8 (Block.ok.part holds15_9 0 324 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 1899 2025) (Block.part data15_7 0 3102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 1899 2025 (by decide +kernel)) (Block.ok.part holds15_7 0 3102 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 797 3127) (Block.part data15_6 0 1899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 797 3127 (by decide +kernel)) (Block.ok.part holds15_6 0 1899 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3569 355) (Block.add data15_4 (Block.part data15_5 0 797)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3569 355 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 797 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2421 1503) (Block.part data15_3 0 3569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2421 1503 (by decide +kernel)) (Block.ok.part holds15_3 0 3569 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1265 2659) (Block.part data15_2 0 2421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1265 2659 (by decide +kernel)) (Block.ok.part holds15_2 0 2421 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1265 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 2993 813) data14_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 2993 813 (by decide +kernel)) holds14_14)

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 2261 1545) (Block.part data14_13 0 2993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 2261 1545 (by decide +kernel)) (Block.ok.part holds14_13 0 2993 (by decide +kernel)))
