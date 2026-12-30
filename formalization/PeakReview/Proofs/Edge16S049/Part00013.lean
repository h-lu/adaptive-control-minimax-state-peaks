module

public import PeakReview.Proofs.Edge16S049.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,473 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S049
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_9 2944 1038) (Block.part data24_10 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 2944 1038 (by decide +kernel)) (Block.ok.part holds24_10 0 2103 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_8 3943 39) (Block.part data24_9 0 2944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3943 39 (by decide +kernel)) (Block.ok.part holds24_9 0 2944 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.part data24_8 1054 2889)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_8 1054 2889 (by decide +kernel))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_7 2037 1945) (Block.part data24_8 0 1054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 2037 1945 (by decide +kernel)) (Block.ok.part holds24_8 0 1054 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_6 2832 1151) (Block.part data24_7 0 2037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 2832 1151 (by decide +kernel)) (Block.ok.part holds24_7 0 2037 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_5 3366 616) (Block.part data24_6 0 2832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 3366 616 (by decide +kernel)) (Block.ok.part holds24_6 0 2832 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.part data24_5 71 3295)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_5 71 3295 (by decide +kernel))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_4 812 3170) (Block.part data24_5 0 71))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 812 3170 (by decide +kernel)) (Block.ok.part holds24_5 0 71 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_3 1621 2361) (Block.part data24_4 0 812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1621 2361 (by decide +kernel)) (Block.ok.part holds24_4 0 812 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 2581 1401) (Block.part data24_3 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2581 1401 (by decide +kernel)) (Block.ok.part holds24_3 0 1621 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 3747 235) (Block.part data24_2 0 2581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3747 235 (by decide +kernel)) (Block.ok.part holds24_2 0 2581 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.part data24_1 959 2788)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 959 2788 (by decide +kernel))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2350 1632) (Block.part data24_1 0 959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2350 1632 (by decide +kernel)) (Block.ok.part holds24_1 0 959 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2350)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2350 (by decide +kernel))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.part data23_17 824 3139)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_17 824 3139 (by decide +kernel))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_16 1620 2342) (Block.part data23_17 0 824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 1620 2342 (by decide +kernel)) (Block.ok.part holds23_17 0 824 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_15 2236 1727) (Block.part data23_16 0 1620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 2236 1727 (by decide +kernel)) (Block.ok.part holds23_16 0 1620 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_14 2698 1264) (Block.part data23_15 0 2236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 2698 1264 (by decide +kernel)) (Block.ok.part holds23_15 0 2236 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_13 3047 915) (Block.part data23_14 0 2698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 3047 915 (by decide +kernel)) (Block.ok.part holds23_14 0 2698 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_12 3506 457) (Block.part data23_13 0 3047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 3506 457 (by decide +kernel)) (Block.ok.part holds23_13 0 3047 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.part data23_12 215 3291)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_12 215 3291 (by decide +kernel))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_11 703 3259) (Block.part data23_12 0 215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 703 3259 (by decide +kernel)) (Block.ok.part holds23_12 0 215 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_10 1271 2692) (Block.part data23_11 0 703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 1271 2692 (by decide +kernel)) (Block.ok.part holds23_11 0 703 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_9 1814 2148) (Block.part data23_10 0 1271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1814 2148 (by decide +kernel)) (Block.ok.part holds23_10 0 1271 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_8 2081 1881) (Block.part data23_9 0 1814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2081 1881 (by decide +kernel)) (Block.ok.part holds23_9 0 1814 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_7 2336 1627) (Block.part data23_8 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2336 1627 (by decide +kernel)) (Block.ok.part holds23_8 0 2081 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 2658 1304) (Block.part data23_7 0 2336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2658 1304 (by decide +kernel)) (Block.ok.part holds23_7 0 2336 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 2889 1074) (Block.part data23_6 0 2658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2889 1074 (by decide +kernel)) (Block.ok.part holds23_6 0 2658 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 3196 766) (Block.part data23_5 0 2889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3196 766 (by decide +kernel)) (Block.ok.part holds23_5 0 2889 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 3624 338) (Block.part data23_4 0 3196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3624 338 (by decide +kernel)) (Block.ok.part holds23_4 0 3196 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.part data23_3 281 3343)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 281 3343 (by decide +kernel))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 975 2988) (Block.part data23_3 0 281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 975 2988 (by decide +kernel)) (Block.ok.part holds23_3 0 281 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1796 2166) (Block.part data23_2 0 975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1796 2166 (by decide +kernel)) (Block.ok.part holds23_2 0 975 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2790 1172) (Block.part data23_1 0 1796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2790 1172 (by decide +kernel)) (Block.ok.part holds23_1 0 1796 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2790 (by decide +kernel))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.part data22_20 1251 2707)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_20 1251 2707 (by decide +kernel))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_19 2499 1458) (Block.part data22_20 0 1251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2499 1458 (by decide +kernel)) (Block.ok.part holds22_20 0 1251 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_18 3745 212) (Block.part data22_19 0 2499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 3745 212 (by decide +kernel)) (Block.ok.part holds22_19 0 2499 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.part data22_18 988 2757)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_18 988 2757 (by decide +kernel))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_17 1944 2013) (Block.part data22_18 0 988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 1944 2013 (by decide +kernel)) (Block.ok.part holds22_18 0 988 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_16 2668 1289) (Block.part data22_17 0 1944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 2668 1289 (by decide +kernel)) (Block.ok.part holds22_17 0 1944 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_15 3263 694) (Block.part data22_16 0 2668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3263 694 (by decide +kernel)) (Block.ok.part holds22_16 0 2668 (by decide +kernel)))
