module

public import PeakReview.Proofs.Edge16S107S011.Part00013

/-! Terminal root 16. The kernel checks every transition on 164,583 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_12 1730 2219) (Block.part data6_13 0 1890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 1730 2219 (by decide +kernel)) (Block.ok.part holds6_13 0 1890 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_11 1505 2443) (Block.part data6_12 0 1730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1505 2443 (by decide +kernel)) (Block.ok.part holds6_12 0 1730 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_10 1328 2621) (Block.part data6_11 0 1505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1328 2621 (by decide +kernel)) (Block.ok.part holds6_11 0 1505 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 995 2953) (Block.part data6_10 0 1328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 995 2953 (by decide +kernel)) (Block.ok.part holds6_10 0 1328 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_8 790 3159) (Block.part data6_9 0 995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 790 3159 (by decide +kernel)) (Block.ok.part holds6_9 0 995 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 527 3421) (Block.part data6_8 0 790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 527 3421 (by decide +kernel)) (Block.ok.part holds6_8 0 790 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 491 3458) (Block.part data6_7 0 527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 491 3458 (by decide +kernel)) (Block.ok.part holds6_7 0 527 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 309 3639) (Block.part data6_6 0 491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 309 3639 (by decide +kernel)) (Block.ok.part holds6_6 0 491 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 153 3796) (Block.part data6_5 0 309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 153 3796 (by decide +kernel)) (Block.ok.part holds6_5 0 309 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 32 3916) (Block.part data6_4 0 153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 32 3916 (by decide +kernel)) (Block.ok.part holds6_4 0 153 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 115 3834) (Block.part data6_3 0 32))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 115 3834 (by decide +kernel)) (Block.ok.part holds6_3 0 32 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 112 3836) (Block.part data6_2 0 115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 112 3836 (by decide +kernel)) (Block.ok.part holds6_2 0 115 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 112 (by decide +kernel)))

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_23 3151 810) data5_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 3151 810 (by decide +kernel)) holds5_24)

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_22 2477 1485) (Block.part data5_23 0 3151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 2477 1485 (by decide +kernel)) (Block.ok.part holds5_23 0 3151 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_21 1999 1962) (Block.part data5_22 0 2477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 1999 1962 (by decide +kernel)) (Block.ok.part holds5_22 0 2477 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_20 1366 2595) (Block.part data5_21 0 1999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 1366 2595 (by decide +kernel)) (Block.ok.part holds5_21 0 1999 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_19 961 3001) (Block.part data5_20 0 1366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 961 3001 (by decide +kernel)) (Block.ok.part holds5_20 0 1366 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_18 420 3541) (Block.part data5_19 0 961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 420 3541 (by decide +kernel)) (Block.ok.part holds5_19 0 961 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_16 3817 144) (Block.add data5_17 (Block.part data5_18 0 420)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 3817 144 (by decide +kernel)) (Block.ok.add holds5_17 (Block.ok.part holds5_18 0 420 (by decide +kernel))))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_15 3160 801) (Block.part data5_16 0 3817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 3160 801 (by decide +kernel)) (Block.ok.part holds5_16 0 3817 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_14 2577 1385) (Block.part data5_15 0 3160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 2577 1385 (by decide +kernel)) (Block.ok.part holds5_15 0 3160 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_13 2077 1884) (Block.part data5_14 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 2077 1884 (by decide +kernel)) (Block.ok.part holds5_14 0 2577 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_12 1622 2340) (Block.part data5_13 0 2077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 1622 2340 (by decide +kernel)) (Block.ok.part holds5_13 0 2077 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_11 969 2992) (Block.part data5_12 0 1622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 969 2992 (by decide +kernel)) (Block.ok.part holds5_12 0 1622 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 435 3526) (Block.part data5_11 0 969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 435 3526 (by decide +kernel)) (Block.ok.part holds5_11 0 969 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_8 3863 98) (Block.add data5_9 (Block.part data5_10 0 435)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3863 98 (by decide +kernel)) (Block.ok.add holds5_9 (Block.ok.part holds5_10 0 435 (by decide +kernel))))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_7 3342 620) (Block.part data5_8 0 3863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3342 620 (by decide +kernel)) (Block.ok.part holds5_8 0 3863 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 2863 1098) (Block.part data5_7 0 3342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2863 1098 (by decide +kernel)) (Block.ok.part holds5_7 0 3342 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 2398 1563) (Block.part data5_6 0 2863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2398 1563 (by decide +kernel)) (Block.ok.part holds5_6 0 2863 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 1873 2089) (Block.part data5_5 0 2398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1873 2089 (by decide +kernel)) (Block.ok.part holds5_5 0 2398 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 1376 2585) (Block.part data5_4 0 1873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1376 2585 (by decide +kernel)) (Block.ok.part holds5_4 0 1873 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 931 3031) (Block.part data5_3 0 1376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 931 3031 (by decide +kernel)) (Block.ok.part holds5_3 0 1376 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 594 3367) (Block.part data5_2 0 931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 594 3367 (by decide +kernel)) (Block.ok.part holds5_2 0 931 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 594 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_20 2936 970) data4_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 2936 970 (by decide +kernel)) holds4_21)

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_19 2083 1824) (Block.part data4_20 0 2936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 2083 1824 (by decide +kernel)) (Block.ok.part holds4_20 0 2936 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_18 1404 2502) (Block.part data4_19 0 2083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 1404 2502 (by decide +kernel)) (Block.ok.part holds4_19 0 2083 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_17 517 3390) (Block.part data4_18 0 1404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 517 3390 (by decide +kernel)) (Block.ok.part holds4_18 0 1404 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 3535 371) (Block.add data4_16 (Block.part data4_17 0 517)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 3535 371 (by decide +kernel)) (Block.ok.add holds4_16 (Block.ok.part holds4_17 0 517 (by decide +kernel))))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 2652 1255) (Block.part data4_15 0 3535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 2652 1255 (by decide +kernel)) (Block.ok.part holds4_15 0 3535 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 1808 2098) (Block.part data4_14 0 2652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 1808 2098 (by decide +kernel)) (Block.ok.part holds4_14 0 2652 (by decide +kernel)))
