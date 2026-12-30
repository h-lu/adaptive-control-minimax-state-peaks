module

public import PeakReview.Proofs.Edge16S104S010.Part00027

/-! Terminal root 16. The kernel checks every transition on 163,119 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 2706 1233) (Block.part data5_16 0 3733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 2706 1233 (by decide +kernel)) (Block.ok.part holds5_16 0 3733 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 1917 2021) (Block.part data5_15 0 2706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1917 2021 (by decide +kernel)) (Block.ok.part holds5_15 0 2706 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 1143 2796) (Block.part data5_14 0 1917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 1143 2796 (by decide +kernel)) (Block.ok.part holds5_14 0 1917 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 276 3663) (Block.part data5_13 0 1143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 276 3663 (by decide +kernel)) (Block.ok.part holds5_13 0 1143 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 3313 626) (Block.add data5_11 (Block.part data5_12 0 276)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3313 626 (by decide +kernel)) (Block.ok.add holds5_11 (Block.ok.part holds5_12 0 276 (by decide +kernel))))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 2584 1354) (Block.part data5_10 0 3313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 2584 1354 (by decide +kernel)) (Block.ok.part holds5_10 0 3313 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 1895 2044) (Block.part data5_9 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1895 2044 (by decide +kernel)) (Block.ok.part holds5_9 0 2584 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 970 2968) (Block.part data5_8 0 1895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 970 2968 (by decide +kernel)) (Block.ok.part holds5_8 0 1895 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 247 3692) (Block.part data5_7 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 247 3692 (by decide +kernel)) (Block.ok.part holds5_7 0 970 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 3502 436) (Block.add data5_5 (Block.part data5_6 0 247)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3502 436 (by decide +kernel)) (Block.ok.add holds5_5 (Block.ok.part holds5_6 0 247 (by decide +kernel))))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2751 1188) (Block.part data5_4 0 3502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2751 1188 (by decide +kernel)) (Block.ok.part holds5_4 0 3502 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 2004 1934) (Block.part data5_3 0 2751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2004 1934 (by decide +kernel)) (Block.ok.part holds5_3 0 2751 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1054 2885) (Block.part data5_2 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1054 2885 (by decide +kernel)) (Block.ok.part holds5_2 0 2004 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1054 (by decide +kernel)))

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_21 3038 836) data4_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_21 3038 836 (by decide +kernel)) holds4_22)

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_20 2261 1613) (Block.part data4_21 0 3038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 2261 1613 (by decide +kernel)) (Block.ok.part holds4_21 0 3038 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_19 1425 2448) (Block.part data4_20 0 2261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 1425 2448 (by decide +kernel)) (Block.ok.part holds4_20 0 2261 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_18 554 3320) (Block.part data4_19 0 1425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 554 3320 (by decide +kernel)) (Block.ok.part holds4_19 0 1425 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 3449 424) (Block.add data4_17 (Block.part data4_18 0 554)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 3449 424 (by decide +kernel)) (Block.ok.add holds4_17 (Block.ok.part holds4_18 0 554 (by decide +kernel))))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 2596 1278) (Block.part data4_16 0 3449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 2596 1278 (by decide +kernel)) (Block.ok.part holds4_16 0 3449 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 1757 2117) (Block.part data4_15 0 2596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 1757 2117 (by decide +kernel)) (Block.ok.part holds4_15 0 2596 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 1208 2665) (Block.part data4_14 0 1757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 1208 2665 (by decide +kernel)) (Block.ok.part holds4_14 0 1757 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_12 536 3338) (Block.part data4_13 0 1208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 536 3338 (by decide +kernel)) (Block.ok.part holds4_13 0 1208 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 3770 104) (Block.add data4_11 (Block.part data4_12 0 536)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 3770 104 (by decide +kernel)) (Block.ok.add holds4_11 (Block.ok.part holds4_12 0 536 (by decide +kernel))))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 2924 949) (Block.part data4_10 0 3770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2924 949 (by decide +kernel)) (Block.ok.part holds4_10 0 3770 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 2152 1722) (Block.part data4_9 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2152 1722 (by decide +kernel)) (Block.ok.part holds4_9 0 2924 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 1297 2577) (Block.part data4_8 0 2152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1297 2577 (by decide +kernel)) (Block.ok.part holds4_8 0 2152 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 476 3397) (Block.part data4_7 0 1297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 476 3397 (by decide +kernel)) (Block.ok.part holds4_7 0 1297 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 3572 302) (Block.add data4_5 (Block.part data4_6 0 476)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3572 302 (by decide +kernel)) (Block.ok.add holds4_5 (Block.ok.part holds4_6 0 476 (by decide +kernel))))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2800 1073) (Block.part data4_4 0 3572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2800 1073 (by decide +kernel)) (Block.ok.part holds4_4 0 3572 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1980 1894) (Block.part data4_3 0 2800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1980 1894 (by decide +kernel)) (Block.ok.part holds4_3 0 2800 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 1057 2817) (Block.part data4_2 0 1980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1057 2817 (by decide +kernel)) (Block.ok.part holds4_2 0 1980 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 1057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 1057 (by decide +kernel)))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_17 3162 698) data3_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_17 3162 698 (by decide +kernel)) holds3_18)

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_16 2398 1462) (Block.part data3_17 0 3162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 2398 1462 (by decide +kernel)) (Block.ok.part holds3_17 0 3162 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_15 1737 2123) (Block.part data3_16 0 2398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 1737 2123 (by decide +kernel)) (Block.ok.part holds3_16 0 2398 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_14 892 2967) (Block.part data3_15 0 1737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 892 2967 (by decide +kernel)) (Block.ok.part holds3_15 0 1737 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_13 175 3685) (Block.part data3_14 0 892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 175 3685 (by decide +kernel)) (Block.ok.part holds3_14 0 892 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 3261 599) (Block.add data3_12 (Block.part data3_13 0 175)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3261 599 (by decide +kernel)) (Block.ok.add holds3_12 (Block.ok.part holds3_13 0 175 (by decide +kernel))))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 2523 1337) (Block.part data3_11 0 3261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2523 1337 (by decide +kernel)) (Block.ok.part holds3_11 0 3261 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_9 1927 1932) (Block.part data3_10 0 2523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 1927 1932 (by decide +kernel)) (Block.ok.part holds3_10 0 2523 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_8 1272 2588) (Block.part data3_9 0 1927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1272 2588 (by decide +kernel)) (Block.ok.part holds3_9 0 1927 (by decide +kernel)))
