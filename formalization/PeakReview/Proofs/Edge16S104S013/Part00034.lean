module

public import PeakReview.Proofs.Edge16S104S013.Part00027

/-! Terminal root 16. The kernel checks every transition on 164,726 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 1608 2305) (Block.part data5_9 0 2428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1608 2305 (by decide +kernel)) (Block.ok.part holds5_9 0 2428 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 624 3289) (Block.part data5_8 0 1608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 624 3289 (by decide +kernel)) (Block.ok.part holds5_8 0 1608 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 3537 376) (Block.add data5_6 (Block.part data5_7 0 624)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3537 376 (by decide +kernel)) (Block.ok.add holds5_6 (Block.ok.part holds5_7 0 624 (by decide +kernel))))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 2932 981) (Block.part data5_5 0 3537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2932 981 (by decide +kernel)) (Block.ok.part holds5_5 0 3537 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2343 1570) (Block.part data5_4 0 2932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2343 1570 (by decide +kernel)) (Block.ok.part holds5_4 0 2932 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1630 2283) (Block.part data5_3 0 2343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1630 2283 (by decide +kernel)) (Block.ok.part holds5_3 0 2343 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 750 3163) (Block.part data5_2 0 1630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 750 3163 (by decide +kernel)) (Block.ok.part holds5_2 0 1630 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 750 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_18 2904 950) data4_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 2904 950 (by decide +kernel)) holds4_19)

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_17 2183 1671) (Block.part data4_18 0 2904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 2183 1671 (by decide +kernel)) (Block.ok.part holds4_18 0 2904 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_16 1205 2649) (Block.part data4_17 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 1205 2649 (by decide +kernel)) (Block.ok.part holds4_17 0 2183 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_15 228 3626) (Block.part data4_16 0 1205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 228 3626 (by decide +kernel)) (Block.ok.part holds4_16 0 1205 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 3156 699) (Block.add data4_14 (Block.part data4_15 0 228)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 3156 699 (by decide +kernel)) (Block.ok.add holds4_14 (Block.ok.part holds4_15 0 228 (by decide +kernel))))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_12 2333 1521) (Block.part data4_13 0 3156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 2333 1521 (by decide +kernel)) (Block.ok.part holds4_13 0 3156 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_11 1514 2340) (Block.part data4_12 0 2333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 1514 2340 (by decide +kernel)) (Block.ok.part holds4_12 0 2333 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_10 604 3250) (Block.part data4_11 0 1514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 604 3250 (by decide +kernel)) (Block.ok.part holds4_11 0 1514 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 3333 521) (Block.add data4_9 (Block.part data4_10 0 604)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3333 521 (by decide +kernel)) (Block.ok.add holds4_9 (Block.ok.part holds4_10 0 604 (by decide +kernel))))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 2496 1358) (Block.part data4_8 0 3333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2496 1358 (by decide +kernel)) (Block.ok.part holds4_8 0 3333 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 1465 2390) (Block.part data4_7 0 2496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1465 2390 (by decide +kernel)) (Block.ok.part holds4_7 0 2496 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_5 402 3452) (Block.part data4_6 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 402 3452 (by decide +kernel)) (Block.ok.part holds4_6 0 1465 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 3202 652) (Block.add data4_4 (Block.part data4_5 0 402)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3202 652 (by decide +kernel)) (Block.ok.add holds4_4 (Block.ok.part holds4_5 0 402 (by decide +kernel))))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 2046 1808) (Block.part data4_3 0 3202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2046 1808 (by decide +kernel)) (Block.ok.part holds4_3 0 3202 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 981 2873) (Block.part data4_2 0 2046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 981 2873 (by decide +kernel)) (Block.ok.part holds4_2 0 2046 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 981 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_14 3277 694) data3_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 3277 694 (by decide +kernel)) holds3_15)

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 2852 1119) (Block.part data3_14 0 3277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 2852 1119 (by decide +kernel)) (Block.ok.part holds3_14 0 3277 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 2421 1550) (Block.part data3_13 0 2852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 2421 1550 (by decide +kernel)) (Block.ok.part holds3_13 0 2852 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 1893 2078) (Block.part data3_12 0 2421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 1893 2078 (by decide +kernel)) (Block.ok.part holds3_12 0 2421 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 1447 2523) (Block.part data3_11 0 1893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 1447 2523 (by decide +kernel)) (Block.ok.part holds3_11 0 1893 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_9 1055 2916) (Block.part data3_10 0 1447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 1055 2916 (by decide +kernel)) (Block.ok.part holds3_10 0 1447 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_8 569 3402) (Block.part data3_9 0 1055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 569 3402 (by decide +kernel)) (Block.ok.part holds3_9 0 1055 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_7 20 3951) (Block.part data3_8 0 569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 20 3951 (by decide +kernel)) (Block.ok.part holds3_8 0 569 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 3446 524) (Block.add data3_6 (Block.part data3_7 0 20)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3446 524 (by decide +kernel)) (Block.ok.add holds3_6 (Block.ok.part holds3_7 0 20 (by decide +kernel))))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 2720 1251) (Block.part data3_5 0 3446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2720 1251 (by decide +kernel)) (Block.ok.part holds3_5 0 3446 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1984 1987) (Block.part data3_4 0 2720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1984 1987 (by decide +kernel)) (Block.ok.part holds3_4 0 2720 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 1267 2704) (Block.part data3_3 0 1984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1267 2704 (by decide +kernel)) (Block.ok.part holds3_3 0 1984 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 688 3283) (Block.part data3_2 0 1267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 688 3283 (by decide +kernel)) (Block.ok.part holds3_2 0 1267 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 688 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.part data2_13 39 3894)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_13 39 3894 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_12 221 3711) (Block.part data2_13 0 39))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 221 3711 (by decide +kernel)) (Block.ok.part holds2_13 0 39 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_11 466 3467) (Block.part data2_12 0 221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 466 3467 (by decide +kernel)) (Block.ok.part holds2_12 0 221 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 600 3332) (Block.part data2_11 0 466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 600 3332 (by decide +kernel)) (Block.ok.part holds2_11 0 466 (by decide +kernel)))
