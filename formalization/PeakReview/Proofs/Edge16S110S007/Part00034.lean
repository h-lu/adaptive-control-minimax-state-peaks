module

public import PeakReview.Proofs.Edge16S110S007.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,725 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 3591 350) (Block.add data6_7 (Block.part data6_8 0 352)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 3591 350 (by decide +kernel)) (Block.ok.add holds6_7 (Block.ok.part holds6_8 0 352 (by decide +kernel))))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 2939 1002) (Block.part data6_6 0 3591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2939 1002 (by decide +kernel)) (Block.ok.part holds6_6 0 3591 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 2334 1607) (Block.part data6_5 0 2939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2334 1607 (by decide +kernel)) (Block.ok.part holds6_5 0 2939 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 1727 2214) (Block.part data6_4 0 2334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1727 2214 (by decide +kernel)) (Block.ok.part holds6_4 0 2334 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1041 2900) (Block.part data6_3 0 1727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1041 2900 (by decide +kernel)) (Block.ok.part holds6_3 0 1727 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 418 3523) (Block.part data6_2 0 1041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 418 3523 (by decide +kernel)) (Block.ok.part holds6_2 0 1041 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 418 (by decide +kernel)))

theorem holds4_22 : Block.ok 16 data4_22 :=
  Block.pass (b := (Block.add (Block.part data5_26 2958 1073) data5_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_26 2958 1073 (by decide +kernel)) holds5_27)

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_25 1932 2099) (Block.part data5_26 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_25 1932 2099 (by decide +kernel)) (Block.ok.part holds5_26 0 2958 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_24 877 3154) (Block.part data5_25 0 1932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_24 877 3154 (by decide +kernel)) (Block.ok.part holds5_25 0 1932 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_22 3732 299) (Block.add data5_23 (Block.part data5_24 0 877)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 3732 299 (by decide +kernel)) (Block.ok.add holds5_23 (Block.ok.part holds5_24 0 877 (by decide +kernel))))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_21 2600 1431) (Block.part data5_22 0 3732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 2600 1431 (by decide +kernel)) (Block.ok.part holds5_22 0 3732 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_20 1529 2502) (Block.part data5_21 0 2600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 1529 2502 (by decide +kernel)) (Block.ok.part holds5_21 0 2600 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_19 770 3261) (Block.part data5_20 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 770 3261 (by decide +kernel)) (Block.ok.part holds5_20 0 1529 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_17 3918 113) (Block.add data5_18 (Block.part data5_19 0 770)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 3918 113 (by decide +kernel)) (Block.ok.add holds5_18 (Block.ok.part holds5_19 0 770 (by decide +kernel))))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_16 3095 936) (Block.part data5_17 0 3918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 3095 936 (by decide +kernel)) (Block.ok.part holds5_17 0 3918 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 2272 1759) (Block.part data5_16 0 3095))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 2272 1759 (by decide +kernel)) (Block.ok.part holds5_16 0 3095 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 1365 2666) (Block.part data5_15 0 2272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1365 2666 (by decide +kernel)) (Block.ok.part holds5_15 0 2272 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 580 3451) (Block.part data5_14 0 1365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 580 3451 (by decide +kernel)) (Block.ok.part holds5_14 0 1365 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_11 3740 291) (Block.add data5_12 (Block.part data5_13 0 580)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 3740 291 (by decide +kernel)) (Block.ok.add holds5_12 (Block.ok.part holds5_13 0 580 (by decide +kernel))))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 2834 1197) (Block.part data5_11 0 3740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 2834 1197 (by decide +kernel)) (Block.ok.part holds5_11 0 3740 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 2062 1969) (Block.part data5_10 0 2834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 2062 1969 (by decide +kernel)) (Block.ok.part holds5_10 0 2834 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 1266 2765) (Block.part data5_9 0 2062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1266 2765 (by decide +kernel)) (Block.ok.part holds5_9 0 2062 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 442 3589) (Block.part data5_8 0 1266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 442 3589 (by decide +kernel)) (Block.ok.part holds5_8 0 1266 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 3642 389) (Block.add data5_6 (Block.part data5_7 0 442)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3642 389 (by decide +kernel)) (Block.ok.add holds5_6 (Block.ok.part holds5_7 0 442 (by decide +kernel))))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 2884 1147) (Block.part data5_5 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2884 1147 (by decide +kernel)) (Block.ok.part holds5_5 0 3642 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2142 1889) (Block.part data5_4 0 2884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2142 1889 (by decide +kernel)) (Block.ok.part holds5_4 0 2884 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1337 2694) (Block.part data5_3 0 2142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1337 2694 (by decide +kernel)) (Block.ok.part holds5_3 0 2142 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 605 3426) (Block.part data5_2 0 1337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 605 3426 (by decide +kernel)) (Block.ok.part holds5_2 0 1337 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 605 (by decide +kernel)))

theorem holds3_19 : Block.ok 16 data3_19 :=
  Block.pass (b := (Block.add (Block.part data4_21 3227 804) data4_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_21 3227 804 (by decide +kernel)) holds4_22)

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_20 2449 1582) (Block.part data4_21 0 3227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 2449 1582 (by decide +kernel)) (Block.ok.part holds4_21 0 3227 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_19 1740 2291) (Block.part data4_20 0 2449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 1740 2291 (by decide +kernel)) (Block.ok.part holds4_20 0 2449 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_18 1010 3021) (Block.part data4_19 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 1010 3021 (by decide +kernel)) (Block.ok.part holds4_19 0 1740 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_17 388 3643) (Block.part data4_18 0 1010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 388 3643 (by decide +kernel)) (Block.ok.part holds4_18 0 1010 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_15 3762 269) (Block.add data4_16 (Block.part data4_17 0 388)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 3762 269 (by decide +kernel)) (Block.ok.add holds4_16 (Block.ok.part holds4_17 0 388 (by decide +kernel))))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_14 3047 984) (Block.part data4_15 0 3762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 3047 984 (by decide +kernel)) (Block.ok.part holds4_15 0 3762 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_13 2565 1466) (Block.part data4_14 0 3047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 2565 1466 (by decide +kernel)) (Block.ok.part holds4_14 0 3047 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_12 1894 2137) (Block.part data4_13 0 2565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 1894 2137 (by decide +kernel)) (Block.ok.part holds4_13 0 2565 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 1157 2874) (Block.part data4_12 0 1894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 1157 2874 (by decide +kernel)) (Block.ok.part holds4_12 0 1894 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 741 3290) (Block.part data4_11 0 1157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 741 3290 (by decide +kernel)) (Block.ok.part holds4_11 0 1157 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 274 3757) (Block.part data4_10 0 741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 274 3757 (by decide +kernel)) (Block.ok.part holds4_10 0 741 (by decide +kernel)))
