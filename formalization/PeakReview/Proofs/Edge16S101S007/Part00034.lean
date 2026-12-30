module

public import PeakReview.Proofs.Edge16S101S007.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,332 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_12 1619 2397) (Block.part data7_13 0 2014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1619 2397 (by decide +kernel)) (Block.ok.part holds7_13 0 2014 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_11 998 3017) (Block.part data7_12 0 1619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 998 3017 (by decide +kernel)) (Block.ok.part holds7_12 0 1619 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_10 331 3685) (Block.part data7_11 0 998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 331 3685 (by decide +kernel)) (Block.ok.part holds7_11 0 998 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 3817 199) (Block.add data7_9 (Block.part data7_10 0 331)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3817 199 (by decide +kernel)) (Block.ok.add holds7_9 (Block.ok.part holds7_10 0 331 (by decide +kernel))))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 3382 634) (Block.part data7_8 0 3817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3382 634 (by decide +kernel)) (Block.ok.part holds7_8 0 3817 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 2815 1200) (Block.part data7_7 0 3382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2815 1200 (by decide +kernel)) (Block.ok.part holds7_7 0 3382 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 2154 1862) (Block.part data7_6 0 2815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2154 1862 (by decide +kernel)) (Block.ok.part holds7_6 0 2815 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 1749 2266) (Block.part data7_5 0 2154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1749 2266 (by decide +kernel)) (Block.ok.part holds7_5 0 2154 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 1198 2818) (Block.part data7_4 0 1749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1198 2818 (by decide +kernel)) (Block.ok.part holds7_4 0 1749 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 667 3348) (Block.part data7_3 0 1198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 667 3348 (by decide +kernel)) (Block.ok.part holds7_3 0 1198 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 370 3646) (Block.part data7_2 0 667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 370 3646 (by decide +kernel)) (Block.ok.part holds7_2 0 667 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 370 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_29 2969 1054) data6_30)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_29 2969 1054 (by decide +kernel)) holds6_30)

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_28 2039 1983) (Block.part data6_29 0 2969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 2039 1983 (by decide +kernel)) (Block.ok.part holds6_29 0 2969 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_27 1228 2795) (Block.part data6_28 0 2039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 1228 2795 (by decide +kernel)) (Block.ok.part holds6_28 0 2039 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_26 440 3582) (Block.part data6_27 0 1228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 440 3582 (by decide +kernel)) (Block.ok.part holds6_27 0 1228 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_24 3741 282) (Block.add data6_25 (Block.part data6_26 0 440)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 3741 282 (by decide +kernel)) (Block.ok.add holds6_25 (Block.ok.part holds6_26 0 440 (by decide +kernel))))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_23 2909 1113) (Block.part data6_24 0 3741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 2909 1113 (by decide +kernel)) (Block.ok.part holds6_24 0 3741 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_22 2218 1805) (Block.part data6_23 0 2909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 2218 1805 (by decide +kernel)) (Block.ok.part holds6_23 0 2909 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_21 1385 2637) (Block.part data6_22 0 2218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 1385 2637 (by decide +kernel)) (Block.ok.part holds6_22 0 2218 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_20 423 3600) (Block.part data6_21 0 1385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 423 3600 (by decide +kernel)) (Block.ok.part holds6_21 0 1385 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_18 3520 503) (Block.add data6_19 (Block.part data6_20 0 423)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 3520 503 (by decide +kernel)) (Block.ok.add holds6_19 (Block.ok.part holds6_20 0 423 (by decide +kernel))))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_17 2489 1534) (Block.part data6_18 0 3520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 2489 1534 (by decide +kernel)) (Block.ok.part holds6_18 0 3520 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_16 1366 2656) (Block.part data6_17 0 2489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1366 2656 (by decide +kernel)) (Block.ok.part holds6_17 0 2489 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_15 252 3771) (Block.part data6_16 0 1366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 252 3771 (by decide +kernel)) (Block.ok.part holds6_16 0 1366 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_13 3127 896) (Block.add data6_14 (Block.part data6_15 0 252)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3127 896 (by decide +kernel)) (Block.ok.add holds6_14 (Block.ok.part holds6_15 0 252 (by decide +kernel))))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_12 1985 2038) (Block.part data6_13 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 1985 2038 (by decide +kernel)) (Block.ok.part holds6_13 0 3127 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_11 887 3135) (Block.part data6_12 0 1985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 887 3135 (by decide +kernel)) (Block.ok.part holds6_12 0 1985 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 3949 73) (Block.add data6_10 (Block.part data6_11 0 887)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 3949 73 (by decide +kernel)) (Block.ok.add holds6_10 (Block.ok.part holds6_11 0 887 (by decide +kernel))))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 2867 1156) (Block.part data6_9 0 3949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 2867 1156 (by decide +kernel)) (Block.ok.part holds6_9 0 3949 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 1938 2084) (Block.part data6_8 0 2867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1938 2084 (by decide +kernel)) (Block.ok.part holds6_8 0 2867 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_6 946 3077) (Block.part data6_7 0 1938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 946 3077 (by decide +kernel)) (Block.ok.part holds6_7 0 1938 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 3730 292) (Block.add data6_5 (Block.part data6_6 0 946)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3730 292 (by decide +kernel)) (Block.ok.add holds6_5 (Block.ok.part holds6_6 0 946 (by decide +kernel))))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 2719 1304) (Block.part data6_4 0 3730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2719 1304 (by decide +kernel)) (Block.ok.part holds6_4 0 3730 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1721 2301) (Block.part data6_3 0 2719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1721 2301 (by decide +kernel)) (Block.ok.part holds6_3 0 2719 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 846 3177) (Block.part data6_2 0 1721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 846 3177 (by decide +kernel)) (Block.ok.part holds6_2 0 1721 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 846 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_23 2851 1100) data5_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 2851 1100 (by decide +kernel)) holds5_24)

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_22 1975 1976) (Block.part data5_23 0 2851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 1975 1976 (by decide +kernel)) (Block.ok.part holds5_23 0 2851 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_21 1155 2795) (Block.part data5_22 0 1975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 1155 2795 (by decide +kernel)) (Block.ok.part holds5_22 0 1975 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_20 434 3517) (Block.part data5_21 0 1155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 434 3517 (by decide +kernel)) (Block.ok.part holds5_21 0 1155 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_18 3580 371) (Block.add data5_19 (Block.part data5_20 0 434)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 3580 371 (by decide +kernel)) (Block.ok.add holds5_19 (Block.ok.part holds5_20 0 434 (by decide +kernel))))
