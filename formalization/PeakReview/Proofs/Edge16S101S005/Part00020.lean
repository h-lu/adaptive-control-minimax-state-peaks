module

public import PeakReview.Proofs.Edge16S101S005.Part00013

/-! Terminal root 16. The kernel checks every transition on 164,745 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 296 3572) (Block.part data8_2 0 422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 296 3572 (by decide +kernel)) (Block.ok.part holds8_2 0 422 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 296 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.part data7_23 272 3723)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_23 272 3723 (by decide +kernel))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_22 319 3675) (Block.part data7_23 0 272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 319 3675 (by decide +kernel)) (Block.ok.part holds7_23 0 272 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_21 473 3521) (Block.part data7_22 0 319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 473 3521 (by decide +kernel)) (Block.ok.part holds7_22 0 319 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_20 684 3310) (Block.part data7_21 0 473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 684 3310 (by decide +kernel)) (Block.ok.part holds7_21 0 473 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_19 897 3098) (Block.part data7_20 0 684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 897 3098 (by decide +kernel)) (Block.ok.part holds7_20 0 684 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_18 1088 2906) (Block.part data7_19 0 897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 1088 2906 (by decide +kernel)) (Block.ok.part holds7_19 0 897 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_17 1215 2779) (Block.part data7_18 0 1088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 1215 2779 (by decide +kernel)) (Block.ok.part holds7_18 0 1088 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_16 1380 2614) (Block.part data7_17 0 1215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1380 2614 (by decide +kernel)) (Block.ok.part holds7_17 0 1215 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_15 1675 2320) (Block.part data7_16 0 1380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 1675 2320 (by decide +kernel)) (Block.ok.part holds7_16 0 1380 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_14 2031 1963) (Block.part data7_15 0 1675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2031 1963 (by decide +kernel)) (Block.ok.part holds7_15 0 1675 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_13 2346 1648) (Block.part data7_14 0 2031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2346 1648 (by decide +kernel)) (Block.ok.part holds7_14 0 2031 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_12 2561 1433) (Block.part data7_13 0 2346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 2561 1433 (by decide +kernel)) (Block.ok.part holds7_13 0 2346 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_11 2809 1186) (Block.part data7_12 0 2561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 2809 1186 (by decide +kernel)) (Block.ok.part holds7_12 0 2561 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_10 2975 1019) (Block.part data7_11 0 2809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2975 1019 (by decide +kernel)) (Block.ok.part holds7_11 0 2809 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_9 2926 1068) (Block.part data7_10 0 2975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2926 1068 (by decide +kernel)) (Block.ok.part holds7_10 0 2975 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 2758 1236) (Block.part data7_9 0 2926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2758 1236 (by decide +kernel)) (Block.ok.part holds7_9 0 2926 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 2549 1446) (Block.part data7_8 0 2758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2549 1446 (by decide +kernel)) (Block.ok.part holds7_8 0 2758 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 2399 1595) (Block.part data7_7 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2399 1595 (by decide +kernel)) (Block.ok.part holds7_7 0 2549 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 2121 1873) (Block.part data7_6 0 2399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2121 1873 (by decide +kernel)) (Block.ok.part holds7_6 0 2399 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 1827 2167) (Block.part data7_5 0 2121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1827 2167 (by decide +kernel)) (Block.ok.part holds7_5 0 2121 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 1360 2635) (Block.part data7_4 0 1827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1360 2635 (by decide +kernel)) (Block.ok.part holds7_4 0 1827 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 928 3066) (Block.part data7_3 0 1360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 928 3066 (by decide +kernel)) (Block.ok.part holds7_3 0 1360 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 573 3421) (Block.part data7_2 0 928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 573 3421 (by decide +kernel)) (Block.ok.part holds7_2 0 928 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 573 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_22 3276 674) data6_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3276 674 (by decide +kernel)) holds6_23)

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_21 2666 1284) (Block.part data6_22 0 3276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 2666 1284 (by decide +kernel)) (Block.ok.part holds6_22 0 3276 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_20 2062 1887) (Block.part data6_21 0 2666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 2062 1887 (by decide +kernel)) (Block.ok.part holds6_21 0 2666 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_19 1448 2502) (Block.part data6_20 0 2062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 1448 2502 (by decide +kernel)) (Block.ok.part holds6_20 0 2062 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_18 877 3073) (Block.part data6_19 0 1448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 877 3073 (by decide +kernel)) (Block.ok.part holds6_19 0 1448 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 252 3698) (Block.part data6_18 0 877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 252 3698 (by decide +kernel)) (Block.ok.part holds6_18 0 877 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_15 3717 233) (Block.add data6_16 (Block.part data6_17 0 252)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 3717 233 (by decide +kernel)) (Block.ok.add holds6_16 (Block.ok.part holds6_17 0 252 (by decide +kernel))))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_14 3323 627) (Block.part data6_15 0 3717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 3323 627 (by decide +kernel)) (Block.ok.part holds6_15 0 3717 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 2944 1006) (Block.part data6_14 0 3323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 2944 1006 (by decide +kernel)) (Block.ok.part holds6_14 0 3323 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 2599 1350) (Block.part data6_13 0 2944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2599 1350 (by decide +kernel)) (Block.ok.part holds6_13 0 2944 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 2205 1745) (Block.part data6_12 0 2599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 2205 1745 (by decide +kernel)) (Block.ok.part holds6_12 0 2599 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 1998 1952) (Block.part data6_11 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1998 1952 (by decide +kernel)) (Block.ok.part holds6_11 0 2205 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 1583 2367) (Block.part data6_10 0 1998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1583 2367 (by decide +kernel)) (Block.ok.part holds6_10 0 1998 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 1112 2837) (Block.part data6_9 0 1583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1112 2837 (by decide +kernel)) (Block.ok.part holds6_9 0 1583 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 519 3431) (Block.part data6_8 0 1112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 519 3431 (by decide +kernel)) (Block.ok.part holds6_8 0 1112 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 3930 20) (Block.add data6_6 (Block.part data6_7 0 519)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3930 20 (by decide +kernel)) (Block.ok.add holds6_6 (Block.ok.part holds6_7 0 519 (by decide +kernel))))
