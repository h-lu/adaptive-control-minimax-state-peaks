module

public import PeakReview.Proofs.Edge16S018.Part00076

/-! Terminal root 16. The kernel checks every transition on 160,201 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_20 1909 2011) (Block.part data16_21 0 3463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 1909 2011 (by decide +kernel)) (Block.ok.part holds16_21 0 3463 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_19 146 3774) (Block.part data16_20 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 146 3774 (by decide +kernel)) (Block.ok.part holds16_20 0 1909 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 2525 1395) (Block.add data16_18 (Block.part data16_19 0 146)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 2525 1395 (by decide +kernel)) (Block.ok.add holds16_18 (Block.ok.part holds16_19 0 146 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 1062 2858) (Block.part data16_17 0 2525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 1062 2858 (by decide +kernel)) (Block.ok.part holds16_17 0 2525 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 3450 469) (Block.add data16_15 (Block.part data16_16 0 1062)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3450 469 (by decide +kernel)) (Block.ok.add holds16_15 (Block.ok.part holds16_16 0 1062 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 1982 1938) (Block.part data16_14 0 3450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 1982 1938 (by decide +kernel)) (Block.ok.part holds16_14 0 3450 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 573 3347) (Block.part data16_13 0 1982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 573 3347 (by decide +kernel)) (Block.ok.part holds16_13 0 1982 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 3170 750) (Block.add data16_11 (Block.part data16_12 0 573)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 3170 750 (by decide +kernel)) (Block.ok.add holds16_11 (Block.ok.part holds16_12 0 573 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 1812 2108) (Block.part data16_10 0 3170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1812 2108 (by decide +kernel)) (Block.ok.part holds16_10 0 3170 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 478 3442) (Block.part data16_9 0 1812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 478 3442 (by decide +kernel)) (Block.ok.part holds16_9 0 1812 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 2982 938) (Block.add data16_7 (Block.part data16_8 0 478)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2982 938 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 478 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 1563 2357) (Block.part data16_6 0 2982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1563 2357 (by decide +kernel)) (Block.ok.part holds16_6 0 2982 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 186 3734) (Block.part data16_5 0 1563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 186 3734 (by decide +kernel)) (Block.ok.part holds16_5 0 1563 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2792 1128) (Block.add data16_3 (Block.part data16_4 0 186)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2792 1128 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 186 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1371 2549) (Block.part data16_2 0 2792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1371 2549 (by decide +kernel)) (Block.ok.part holds16_2 0 2792 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1371 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_19 2247 1618) data15_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2247 1618 (by decide +kernel)) holds15_20)

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_18 648 3217) (Block.part data15_19 0 2247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 648 3217 (by decide +kernel)) (Block.ok.part holds15_19 0 2247 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 2941 924) (Block.add data15_17 (Block.part data15_18 0 648)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 2941 924 (by decide +kernel)) (Block.ok.add holds15_17 (Block.ok.part holds15_18 0 648 (by decide +kernel))))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 1367 2498) (Block.part data15_16 0 2941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 1367 2498 (by decide +kernel)) (Block.ok.part holds15_16 0 2941 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 3678 187) (Block.add data15_14 (Block.part data15_15 0 1367)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 3678 187 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 1367 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 2165 1700) (Block.part data15_13 0 3678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 2165 1700 (by decide +kernel)) (Block.ok.part holds15_13 0 3678 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 645 3220) (Block.part data15_12 0 2165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 645 3220 (by decide +kernel)) (Block.ok.part holds15_12 0 2165 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 2990 875) (Block.add data15_10 (Block.part data15_11 0 645)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2990 875 (by decide +kernel)) (Block.ok.add holds15_10 (Block.ok.part holds15_11 0 645 (by decide +kernel))))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 1536 2329) (Block.part data15_9 0 2990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1536 2329 (by decide +kernel)) (Block.ok.part holds15_9 0 2990 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_7 32 3833) (Block.part data15_8 0 1536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 32 3833 (by decide +kernel)) (Block.ok.part holds15_8 0 1536 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 2334 1531) (Block.add data15_6 (Block.part data15_7 0 32)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2334 1531 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 32 (by decide +kernel))))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 771 3094) (Block.part data15_5 0 2334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 771 3094 (by decide +kernel)) (Block.ok.part holds15_5 0 2334 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3025 840) (Block.add data15_3 (Block.part data15_4 0 771)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3025 840 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 771 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1551 2314) (Block.part data15_2 0 3025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1551 2314 (by decide +kernel)) (Block.ok.part holds15_2 0 3025 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1551 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 2359 1433) data14_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 2359 1433 (by decide +kernel)) holds14_14)

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 865 2927) (Block.part data14_13 0 2359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 865 2927 (by decide +kernel)) (Block.ok.part holds14_13 0 2359 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 3227 565) (Block.add data14_11 (Block.part data14_12 0 865)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3227 565 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 865 (by decide +kernel))))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 1946 1847) (Block.part data14_10 0 3227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 1946 1847 (by decide +kernel)) (Block.ok.part holds14_10 0 3227 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 528 3264) (Block.part data14_9 0 1946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 528 3264 (by decide +kernel)) (Block.ok.part holds14_9 0 1946 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 2877 915) (Block.add data14_7 (Block.part data14_8 0 528)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 2877 915 (by decide +kernel)) (Block.ok.add holds14_7 (Block.ok.part holds14_8 0 528 (by decide +kernel))))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 1494 2298) (Block.part data14_6 0 2877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 1494 2298 (by decide +kernel)) (Block.ok.part holds14_6 0 2877 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 113 3680) (Block.part data14_5 0 1494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 113 3680 (by decide +kernel)) (Block.ok.part holds14_5 0 1494 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2575 1217) (Block.add data14_3 (Block.part data14_4 0 113)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2575 1217 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 113 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1317 2475) (Block.part data14_2 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1317 2475 (by decide +kernel)) (Block.ok.part holds14_2 0 2575 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1317 (by decide +kernel)))
