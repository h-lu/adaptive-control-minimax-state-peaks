module

public import PeakReview.Proofs.Edge16S096S005.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,392 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_13 3033 966) (Block.part data4_14 0 2212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 3033 966 (by decide +kernel)) (Block.ok.part holds4_14 0 2212 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_12 3948 52) (Block.part data4_13 0 3033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 3948 52 (by decide +kernel)) (Block.ok.part holds4_13 0 3033 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.part data4_12 860 3088)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_12 860 3088 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_11 1582 2417) (Block.part data4_12 0 860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 1582 2417 (by decide +kernel)) (Block.ok.part holds4_12 0 860 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_10 2421 1579) (Block.part data4_11 0 1582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 2421 1579 (by decide +kernel)) (Block.ok.part holds4_11 0 1582 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_9 3331 668) (Block.part data4_10 0 2421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3331 668 (by decide +kernel)) (Block.ok.part holds4_10 0 2421 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.part data4_9 56 3275)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_9 56 3275 (by decide +kernel))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 617 3383) (Block.part data4_9 0 56))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 617 3383 (by decide +kernel)) (Block.ok.part holds4_9 0 56 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 1231 2768) (Block.part data4_8 0 617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1231 2768 (by decide +kernel)) (Block.ok.part holds4_8 0 617 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 1893 2107) (Block.part data4_7 0 1231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1893 2107 (by decide +kernel)) (Block.ok.part holds4_7 0 1231 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 2560 1439) (Block.part data4_6 0 1893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2560 1439 (by decide +kernel)) (Block.ok.part holds4_6 0 1893 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 3274 726) (Block.part data4_5 0 2560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3274 726 (by decide +kernel)) (Block.ok.part holds4_5 0 2560 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 3907 92) (Block.part data4_4 0 3274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3907 92 (by decide +kernel)) (Block.ok.part holds4_4 0 3274 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_3 517 3390)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 517 3390 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1288 2712) (Block.part data4_3 0 517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1288 2712 (by decide +kernel)) (Block.ok.part holds4_3 0 517 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2206 1793) (Block.part data4_2 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2206 1793 (by decide +kernel)) (Block.ok.part holds4_2 0 1288 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3132 867) (Block.part data4_1 0 2206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3132 867 (by decide +kernel)) (Block.ok.part holds4_1 0 2206 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3132)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3132 (by decide +kernel))

theorem holds2_18 : Block.ok 16 data2_18 :=
  Block.pass (b := (Block.add (Block.part data3_19 3356 645) data3_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_19 3356 645 (by decide +kernel)) holds3_20)

theorem holds2_17 : Block.ok 16 data2_17 :=
  Block.pass (b := (Block.add (Block.part data3_18 2759 1242) (Block.part data3_19 0 3356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_18 2759 1242 (by decide +kernel)) (Block.ok.part holds3_19 0 3356 (by decide +kernel)))

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.add (Block.part data3_17 2168 1833) (Block.part data3_18 0 2759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_17 2168 1833 (by decide +kernel)) (Block.ok.part holds3_18 0 2759 (by decide +kernel)))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_16 1689 2312) (Block.part data3_17 0 2168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 1689 2312 (by decide +kernel)) (Block.ok.part holds3_17 0 2168 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_15 1308 2694) (Block.part data3_16 0 1689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 1308 2694 (by decide +kernel)) (Block.ok.part holds3_16 0 1689 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_14 838 3163) (Block.part data3_15 0 1308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 838 3163 (by decide +kernel)) (Block.ok.part holds3_15 0 1308 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 455 3546) (Block.part data3_14 0 838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 455 3546 (by decide +kernel)) (Block.ok.part holds3_14 0 838 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 24 3977) (Block.part data3_13 0 455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 24 3977 (by decide +kernel)) (Block.ok.part holds3_13 0 455 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 3634 368) (Block.add data3_11 (Block.part data3_12 0 24)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3634 368 (by decide +kernel)) (Block.ok.add holds3_11 (Block.ok.part holds3_12 0 24 (by decide +kernel))))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 3340 661) (Block.part data3_10 0 3634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3340 661 (by decide +kernel)) (Block.ok.part holds3_10 0 3634 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 2912 1089) (Block.part data3_9 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 2912 1089 (by decide +kernel)) (Block.ok.part holds3_9 0 3340 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 2416 1585) (Block.part data3_8 0 2912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2416 1585 (by decide +kernel)) (Block.ok.part holds3_8 0 2912 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 1957 2044) (Block.part data3_7 0 2416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1957 2044 (by decide +kernel)) (Block.ok.part holds3_7 0 2416 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 1446 2556) (Block.part data3_6 0 1957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1446 2556 (by decide +kernel)) (Block.ok.part holds3_6 0 1957 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1193 2808) (Block.part data3_5 0 1446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1193 2808 (by decide +kernel)) (Block.ok.part holds3_5 0 1446 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 903 3098) (Block.part data3_4 0 1193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 903 3098 (by decide +kernel)) (Block.ok.part holds3_4 0 1193 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 640 3361) (Block.part data3_3 0 903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 640 3361 (by decide +kernel)) (Block.ok.part holds3_3 0 903 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 300 3701) (Block.part data3_2 0 640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 300 3701 (by decide +kernel)) (Block.ok.part holds3_2 0 640 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 300 (by decide +kernel)))

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_17 2966 1054) data2_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_17 2966 1054 (by decide +kernel)) holds2_18)

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_16 1719 2301) (Block.part data2_17 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_16 1719 2301 (by decide +kernel)) (Block.ok.part holds2_17 0 2966 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_15 590 3430) (Block.part data2_16 0 1719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_15 590 3430 (by decide +kernel)) (Block.ok.part holds2_16 0 1719 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_13 3467 553) (Block.add data2_14 (Block.part data2_15 0 590)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3467 553 (by decide +kernel)) (Block.ok.add holds2_14 (Block.ok.part holds2_15 0 590 (by decide +kernel))))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_12 2495 1525) (Block.part data2_13 0 3467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 2495 1525 (by decide +kernel)) (Block.ok.part holds2_13 0 3467 (by decide +kernel)))
