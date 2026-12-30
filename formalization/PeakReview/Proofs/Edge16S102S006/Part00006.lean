module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S102S006.Data

/-! Terminal root 16. The kernel checks every transition on 166,502 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1567 532)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1567 532 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 886 681)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 886 681 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 886)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 886 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_2 1941 1157)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1941 1157 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 576 1365)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 576 1365 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 2292 806) (Block.part data4_2 0 576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2292 806 (by decide +kernel)) (Block.ok.part holds4_2 0 576 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 980 1312)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 980 1312 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 2739 359) (Block.part data4_1 0 980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2739 359 (by decide +kernel)) (Block.ok.part holds4_1 0 980 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1428 1311)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1428 1311 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1428)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1428 (by decide +kernel))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.part data3_6 2041 1800)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 2041 1800 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.part data3_6 251 1790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 251 1790 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_5 2290 1551) (Block.part data3_6 0 251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2290 1551 (by decide +kernel)) (Block.ok.part holds3_6 0 251 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_5 423 1867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 423 1867 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_4 2384 1457) (Block.part data3_5 0 423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2384 1457 (by decide +kernel)) (Block.ok.part holds3_5 0 423 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_4 634 1750)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 634 1750 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_3 2656 1185) (Block.part data3_4 0 634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2656 1185 (by decide +kernel)) (Block.ok.part holds3_4 0 634 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_3 697 1959)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 697 1959 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 2430 1411) (Block.part data3_3 0 697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2430 1411 (by decide +kernel)) (Block.ok.part holds3_3 0 697 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 607 1823)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 607 1823 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 2517 1324) (Block.part data3_2 0 607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2517 1324 (by decide +kernel)) (Block.ok.part holds3_2 0 607 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 447 2070)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 447 2070 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2216 1625) (Block.part data3_1 0 447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2216 1625 (by decide +kernel)) (Block.ok.part holds3_1 0 447 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2216)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2216 (by decide +kernel))

theorem holds1_15 : Block.ok 16 data1_15 :=
  Block.pass (b := (Block.part data2_13 214 3719)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_13 214 3719 (by decide +kernel))

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_12 597 3335) (Block.part data2_13 0 214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 597 3335 (by decide +kernel)) (Block.ok.part holds2_13 0 214 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_11 1097 2835) (Block.part data2_12 0 597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 1097 2835 (by decide +kernel)) (Block.ok.part holds2_12 0 597 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_10 1503 2429) (Block.part data2_11 0 1097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 1503 2429 (by decide +kernel)) (Block.ok.part holds2_11 0 1097 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_9 1710 2222) (Block.part data2_10 0 1503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 1710 2222 (by decide +kernel)) (Block.ok.part holds2_10 0 1503 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_8 2348 1584) (Block.part data2_9 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 2348 1584 (by decide +kernel)) (Block.ok.part holds2_9 0 1710 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_7 2874 1058) (Block.part data2_8 0 2348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2874 1058 (by decide +kernel)) (Block.ok.part holds2_8 0 2348 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 3261 671) (Block.part data2_7 0 2874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3261 671 (by decide +kernel)) (Block.ok.part holds2_7 0 2874 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 3790 142) (Block.part data2_6 0 3261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 3790 142 (by decide +kernel)) (Block.ok.part holds2_6 0 3261 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_5 450 3340)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_5 450 3340 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 919 3013) (Block.part data2_5 0 450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 919 3013 (by decide +kernel)) (Block.ok.part holds2_5 0 450 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1441 2491) (Block.part data2_4 0 919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1441 2491 (by decide +kernel)) (Block.ok.part holds2_4 0 919 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2096 1836) (Block.part data2_3 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2096 1836 (by decide +kernel)) (Block.ok.part holds2_3 0 1441 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2766 1166) (Block.part data2_2 0 2096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2766 1166 (by decide +kernel)) (Block.ok.part holds2_2 0 2096 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3370 562) (Block.part data2_1 0 2766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3370 562 (by decide +kernel)) (Block.ok.part holds2_1 0 2766 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3370)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3370 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_14 3103 919) data1_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_14 3103 919 (by decide +kernel)) holds1_15)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_13 2168 1854) (Block.part data1_14 0 3103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_13 2168 1854 (by decide +kernel)) (Block.ok.part holds1_14 0 3103 (by decide +kernel)))
