module

public import PeakReview.Proofs.Edge16S110S009.Part00041

/-! Terminal root 16. The kernel checks every transition on 166,802 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 820 3185) (Block.part data4_2 0 1543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 820 3185 (by decide +kernel)) (Block.ok.part holds4_2 0 1543 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 820 (by decide +kernel)))

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.add (Block.part data3_17 3593 429) data3_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_17 3593 429 (by decide +kernel)) holds3_18)

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_16 3282 740) (Block.part data3_17 0 3593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 3282 740 (by decide +kernel)) (Block.ok.part holds3_17 0 3593 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_15 2787 1235) (Block.part data3_16 0 3282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 2787 1235 (by decide +kernel)) (Block.ok.part holds3_16 0 3282 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_14 2386 1636) (Block.part data3_15 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 2386 1636 (by decide +kernel)) (Block.ok.part holds3_15 0 2787 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 1936 2086) (Block.part data3_14 0 2386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 1936 2086 (by decide +kernel)) (Block.ok.part holds3_14 0 2386 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 1432 2590) (Block.part data3_13 0 1936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 1432 2590 (by decide +kernel)) (Block.ok.part holds3_13 0 1936 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 1034 2988) (Block.part data3_12 0 1432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 1034 2988 (by decide +kernel)) (Block.ok.part holds3_12 0 1432 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 410 3612) (Block.part data3_11 0 1034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 410 3612 (by decide +kernel)) (Block.ok.part holds3_11 0 1034 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 3866 156) (Block.add data3_9 (Block.part data3_10 0 410)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3866 156 (by decide +kernel)) (Block.ok.add holds3_9 (Block.ok.part holds3_10 0 410 (by decide +kernel))))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 3356 666) (Block.part data3_8 0 3866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3356 666 (by decide +kernel)) (Block.ok.part holds3_8 0 3866 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 2909 1113) (Block.part data3_7 0 3356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2909 1113 (by decide +kernel)) (Block.ok.part holds3_7 0 3356 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 2468 1554) (Block.part data3_6 0 2909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2468 1554 (by decide +kernel)) (Block.ok.part holds3_6 0 2909 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1920 2102) (Block.part data3_5 0 2468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1920 2102 (by decide +kernel)) (Block.ok.part holds3_5 0 2468 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1464 2558) (Block.part data3_4 0 1920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1464 2558 (by decide +kernel)) (Block.ok.part holds3_4 0 1920 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 993 3029) (Block.part data3_3 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 993 3029 (by decide +kernel)) (Block.ok.part holds3_3 0 1464 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 564 3458) (Block.part data3_2 0 993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 564 3458 (by decide +kernel)) (Block.ok.part holds3_2 0 993 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 564 (by decide +kernel)))

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_15 3416 531) data2_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_15 3416 531 (by decide +kernel)) holds2_16)

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_14 2782 1165) (Block.part data2_15 0 3416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 2782 1165 (by decide +kernel)) (Block.ok.part holds2_15 0 3416 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_13 1971 1976) (Block.part data2_14 0 2782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 1971 1976 (by decide +kernel)) (Block.ok.part holds2_14 0 2782 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 1275 2671) (Block.part data2_13 0 1971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 1275 2671 (by decide +kernel)) (Block.ok.part holds2_13 0 1971 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 646 3301) (Block.part data2_12 0 1275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 646 3301 (by decide +kernel)) (Block.ok.part holds2_12 0 1275 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 27 3920) (Block.part data2_11 0 646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 27 3920 (by decide +kernel)) (Block.ok.part holds2_11 0 646 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 3458 488) (Block.add data2_9 (Block.part data2_10 0 27)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3458 488 (by decide +kernel)) (Block.ok.add holds2_9 (Block.ok.part holds2_10 0 27 (by decide +kernel))))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 3174 773) (Block.part data2_8 0 3458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3174 773 (by decide +kernel)) (Block.ok.part holds2_8 0 3458 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 2614 1333) (Block.part data2_7 0 3174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2614 1333 (by decide +kernel)) (Block.ok.part holds2_7 0 3174 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 2230 1717) (Block.part data2_6 0 2614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2230 1717 (by decide +kernel)) (Block.ok.part holds2_6 0 2614 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1767 2179) (Block.part data2_5 0 2230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1767 2179 (by decide +kernel)) (Block.ok.part holds2_5 0 2230 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1302 2645) (Block.part data2_4 0 1767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1302 2645 (by decide +kernel)) (Block.ok.part holds2_4 0 1767 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 981 2966) (Block.part data2_3 0 1302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 981 2966 (by decide +kernel)) (Block.ok.part holds2_3 0 1302 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 669 3278) (Block.part data2_2 0 981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 669 3278 (by decide +kernel)) (Block.ok.part holds2_2 0 981 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 669 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_13 3478 533) data1_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_13 3478 533 (by decide +kernel)) holds1_14)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_12 3006 1004) (Block.part data1_13 0 3478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 3006 1004 (by decide +kernel)) (Block.ok.part holds1_13 0 3478 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_11 2597 1414) (Block.part data1_12 0 3006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 2597 1414 (by decide +kernel)) (Block.ok.part holds1_12 0 3006 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_10 2028 1982) (Block.part data1_11 0 2597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 2028 1982 (by decide +kernel)) (Block.ok.part holds1_11 0 2597 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 1522 2489) (Block.part data1_10 0 2028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1522 2489 (by decide +kernel)) (Block.ok.part holds1_10 0 2028 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 894 3117) (Block.part data1_9 0 1522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 894 3117 (by decide +kernel)) (Block.ok.part holds1_9 0 1522 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_7 238 3772) (Block.part data1_8 0 894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 238 3772 (by decide +kernel)) (Block.ok.part holds1_8 0 894 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 3533 477) (Block.add data1_6 (Block.part data1_7 0 238)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3533 477 (by decide +kernel)) (Block.ok.add holds1_6 (Block.ok.part holds1_7 0 238 (by decide +kernel))))
