module

public import PeakReview.Proofs.Edge20S014.Part00076

/-! Terminal root 20. The kernel checks every transition on 166,250 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 370))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 370 (by decide +kernel)))

theorem holds9_20 : Block.ok 20 data9_20 :=
  Block.pass (b := (Block.add (Block.part data10_22 3545 462) data10_23)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_22 3545 462 (by decide +kernel)) holds10_23)

theorem holds9_19 : Block.ok 20 data9_19 :=
  Block.pass (b := (Block.add (Block.part data10_21 3039 969) (Block.part data10_22 0 3545))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_21 3039 969 (by decide +kernel)) (Block.ok.part holds10_22 0 3545 (by decide +kernel)))

theorem holds9_18 : Block.ok 20 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_20 2519 1488) (Block.part data10_21 0 3039))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_20 2519 1488 (by decide +kernel)) (Block.ok.part holds10_21 0 3039 (by decide +kernel)))

theorem holds9_17 : Block.ok 20 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_19 1984 2024) (Block.part data10_20 0 2519))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_19 1984 2024 (by decide +kernel)) (Block.ok.part holds10_20 0 2519 (by decide +kernel)))

theorem holds9_16 : Block.ok 20 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_18 1561 2446) (Block.part data10_19 0 1984))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_18 1561 2446 (by decide +kernel)) (Block.ok.part holds10_19 0 1984 (by decide +kernel)))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_17 1108 2899) (Block.part data10_18 0 1561))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_17 1108 2899 (by decide +kernel)) (Block.ok.part holds10_18 0 1561 (by decide +kernel)))

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_16 632 3376) (Block.part data10_17 0 1108))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_16 632 3376 (by decide +kernel)) (Block.ok.part holds10_17 0 1108 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_15 24 3983) (Block.part data10_16 0 632))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 24 3983 (by decide +kernel)) (Block.ok.part holds10_16 0 632 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_13 3391 616) (Block.add data10_14 (Block.part data10_15 0 24)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 3391 616 (by decide +kernel)) (Block.ok.add holds10_14 (Block.ok.part holds10_15 0 24 (by decide +kernel))))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_12 2687 1320) (Block.part data10_13 0 3391))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 2687 1320 (by decide +kernel)) (Block.ok.part holds10_13 0 3391 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_11 1975 2033) (Block.part data10_12 0 2687))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 1975 2033 (by decide +kernel)) (Block.ok.part holds10_12 0 2687 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_10 1233 2774) (Block.part data10_11 0 1975))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 1233 2774 (by decide +kernel)) (Block.ok.part holds10_11 0 1975 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_9 600 3408) (Block.part data10_10 0 1233))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 600 3408 (by decide +kernel)) (Block.ok.part holds10_10 0 1233 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_8 174 3833) (Block.part data10_9 0 600))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 174 3833 (by decide +kernel)) (Block.ok.part holds10_9 0 600 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 3704 303) (Block.add data10_7 (Block.part data10_8 0 174)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3704 303 (by decide +kernel)) (Block.ok.add holds10_7 (Block.ok.part holds10_8 0 174 (by decide +kernel))))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 3097 910) (Block.part data10_6 0 3704))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3097 910 (by decide +kernel)) (Block.ok.part holds10_6 0 3704 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 2418 1590) (Block.part data10_5 0 3097))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2418 1590 (by decide +kernel)) (Block.ok.part holds10_5 0 3097 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 1807 2200) (Block.part data10_4 0 2418))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 1807 2200 (by decide +kernel)) (Block.ok.part holds10_4 0 2418 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 1196 2812) (Block.part data10_3 0 1807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1196 2812 (by decide +kernel)) (Block.ok.part holds10_3 0 1807 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 548 3459) (Block.part data10_2 0 1196))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 548 3459 (by decide +kernel)) (Block.ok.part holds10_2 0 1196 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 548))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 548 (by decide +kernel)))

theorem holds8_15 : Block.ok 20 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_19 2777 1190) data9_20)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 2777 1190 (by decide +kernel)) holds9_20)

theorem holds8_14 : Block.ok 20 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_18 1546 2421) (Block.part data9_19 0 2777))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 1546 2421 (by decide +kernel)) (Block.ok.part holds9_19 0 2777 (by decide +kernel)))

theorem holds8_13 : Block.ok 20 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_17 498 3469) (Block.part data9_18 0 1546))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 498 3469 (by decide +kernel)) (Block.ok.part holds9_18 0 1546 (by decide +kernel)))

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_15 3354 613) (Block.add data9_16 (Block.part data9_17 0 498)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 3354 613 (by decide +kernel)) (Block.ok.add holds9_16 (Block.ok.part holds9_17 0 498 (by decide +kernel))))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_14 2224 1743) (Block.part data9_15 0 3354))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2224 1743 (by decide +kernel)) (Block.ok.part holds9_15 0 3354 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_13 954 3013) (Block.part data9_14 0 2224))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 954 3013 (by decide +kernel)) (Block.ok.part holds9_14 0 2224 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_11 3577 390) (Block.add data9_12 (Block.part data9_13 0 954)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3577 390 (by decide +kernel)) (Block.ok.add holds9_12 (Block.ok.part holds9_13 0 954 (by decide +kernel))))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_10 2244 1723) (Block.part data9_11 0 3577))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 2244 1723 (by decide +kernel)) (Block.ok.part holds9_11 0 3577 (by decide +kernel)))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_9 916 3051) (Block.part data9_10 0 2244))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 916 3051 (by decide +kernel)) (Block.ok.part holds9_10 0 2244 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 3663 304) (Block.add data9_8 (Block.part data9_9 0 916)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 3663 304 (by decide +kernel)) (Block.ok.add holds9_8 (Block.ok.part holds9_9 0 916 (by decide +kernel))))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_6 2354 1613) (Block.part data9_7 0 3663))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2354 1613 (by decide +kernel)) (Block.ok.part holds9_7 0 3663 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_5 986 2981) (Block.part data9_6 0 2354))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 986 2981 (by decide +kernel)) (Block.ok.part holds9_6 0 2354 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 3695 272) (Block.add data9_4 (Block.part data9_5 0 986)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3695 272 (by decide +kernel)) (Block.ok.add holds9_4 (Block.ok.part holds9_5 0 986 (by decide +kernel))))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 2364 1603) (Block.part data9_3 0 3695))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2364 1603 (by decide +kernel)) (Block.ok.part holds9_3 0 3695 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 1223 2744) (Block.part data9_2 0 2364))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1223 2744 (by decide +kernel)) (Block.ok.part holds9_2 0 2364 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 1223))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 1223 (by decide +kernel)))

theorem holds7_10 : Block.ok 20 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_14 2341 1595) data8_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2341 1595 (by decide +kernel)) holds8_15)

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_13 535 3401) (Block.part data8_14 0 2341))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 535 3401 (by decide +kernel)) (Block.ok.part holds8_14 0 2341 (by decide +kernel)))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_11 2721 1215) (Block.add data8_12 (Block.part data8_13 0 535)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2721 1215 (by decide +kernel)) (Block.ok.add holds8_12 (Block.ok.part holds8_13 0 535 (by decide +kernel))))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_10 1000 2937) (Block.part data8_11 0 2721))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 1000 2937 (by decide +kernel)) (Block.ok.part holds8_11 0 2721 (by decide +kernel)))
