module

public import PeakReview.Proofs.Edge16S110S006.Part00020

/-! Terminal root 16. The kernel checks every transition on 164,610 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 537 3442) (Block.part data5_15 0 1156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 537 3442 (by decide +kernel)) (Block.ok.part holds5_15 0 1156 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_12 3799 180) (Block.add data5_13 (Block.part data5_14 0 537)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 3799 180 (by decide +kernel)) (Block.ok.add holds5_13 (Block.ok.part holds5_14 0 537 (by decide +kernel))))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_11 2979 1000) (Block.part data5_12 0 3799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 2979 1000 (by decide +kernel)) (Block.ok.part holds5_12 0 3799 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 2235 1744) (Block.part data5_11 0 2979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 2235 1744 (by decide +kernel)) (Block.ok.part holds5_11 0 2979 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 1317 2662) (Block.part data5_10 0 2235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1317 2662 (by decide +kernel)) (Block.ok.part holds5_10 0 2235 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 512 3467) (Block.part data5_9 0 1317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 512 3467 (by decide +kernel)) (Block.ok.part holds5_9 0 1317 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 3797 181) (Block.add data5_7 (Block.part data5_8 0 512)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3797 181 (by decide +kernel)) (Block.ok.add holds5_7 (Block.ok.part holds5_8 0 512 (by decide +kernel))))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 3243 736) (Block.part data5_6 0 3797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3243 736 (by decide +kernel)) (Block.ok.part holds5_6 0 3797 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 2518 1461) (Block.part data5_5 0 3243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2518 1461 (by decide +kernel)) (Block.ok.part holds5_5 0 3243 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 1892 2087) (Block.part data5_4 0 2518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1892 2087 (by decide +kernel)) (Block.ok.part holds5_4 0 2518 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1097 2882) (Block.part data5_3 0 1892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1097 2882 (by decide +kernel)) (Block.ok.part holds5_3 0 1892 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 375 3604) (Block.part data5_2 0 1097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 375 3604 (by decide +kernel)) (Block.ok.part holds5_2 0 1097 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 375 (by decide +kernel)))

theorem holds3_19 : Block.ok 16 data3_19 :=
  Block.pass (b := (Block.add (Block.part data4_21 3353 592) data4_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_21 3353 592 (by decide +kernel)) holds4_22)

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_20 2793 1152) (Block.part data4_21 0 3353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 2793 1152 (by decide +kernel)) (Block.ok.part holds4_21 0 3353 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_19 2146 1799) (Block.part data4_20 0 2793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 2146 1799 (by decide +kernel)) (Block.ok.part holds4_20 0 2793 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_18 1591 2353) (Block.part data4_19 0 2146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 1591 2353 (by decide +kernel)) (Block.ok.part holds4_19 0 2146 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_17 1152 2793) (Block.part data4_18 0 1591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 1152 2793 (by decide +kernel)) (Block.ok.part holds4_18 0 1591 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 557 3388) (Block.part data4_17 0 1152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 557 3388 (by decide +kernel)) (Block.ok.part holds4_17 0 1152 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_14 3827 118) (Block.add data4_15 (Block.part data4_16 0 557)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 3827 118 (by decide +kernel)) (Block.ok.add holds4_15 (Block.ok.part holds4_16 0 557 (by decide +kernel))))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_13 3307 637) (Block.part data4_14 0 3827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 3307 637 (by decide +kernel)) (Block.ok.part holds4_14 0 3827 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_12 2684 1261) (Block.part data4_13 0 3307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 2684 1261 (by decide +kernel)) (Block.ok.part holds4_13 0 3307 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 2080 1865) (Block.part data4_12 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 2080 1865 (by decide +kernel)) (Block.ok.part holds4_12 0 2684 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 1525 2420) (Block.part data4_11 0 2080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 1525 2420 (by decide +kernel)) (Block.ok.part holds4_11 0 2080 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 829 3115) (Block.part data4_10 0 1525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 829 3115 (by decide +kernel)) (Block.ok.part holds4_10 0 1525 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 200 3745) (Block.part data4_9 0 829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 200 3745 (by decide +kernel)) (Block.ok.part holds4_9 0 829 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 3501 444) (Block.add data4_7 (Block.part data4_8 0 200)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3501 444 (by decide +kernel)) (Block.ok.add holds4_7 (Block.ok.part holds4_8 0 200 (by decide +kernel))))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 2958 987) (Block.part data4_6 0 3501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2958 987 (by decide +kernel)) (Block.ok.part holds4_6 0 3501 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 2402 1542) (Block.part data4_5 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2402 1542 (by decide +kernel)) (Block.ok.part holds4_5 0 2958 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 1724 2221) (Block.part data4_4 0 2402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1724 2221 (by decide +kernel)) (Block.ok.part holds4_4 0 2402 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1175 2770) (Block.part data4_3 0 1724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1175 2770 (by decide +kernel)) (Block.ok.part holds4_3 0 1724 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 551 3394) (Block.part data4_2 0 1175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 551 3394 (by decide +kernel)) (Block.ok.part holds4_2 0 1175 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 551 (by decide +kernel)))

theorem holds2_17 : Block.ok 16 data2_17 :=
  Block.pass (b := (Block.add (Block.part data3_18 3414 531) data3_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_18 3414 531 (by decide +kernel)) holds3_19)

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.add (Block.part data3_17 3069 876) (Block.part data3_18 0 3414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_17 3069 876 (by decide +kernel)) (Block.ok.part holds3_18 0 3414 (by decide +kernel)))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_16 2703 1242) (Block.part data3_17 0 3069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 2703 1242 (by decide +kernel)) (Block.ok.part holds3_17 0 3069 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_15 2215 1730) (Block.part data3_16 0 2703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 2215 1730 (by decide +kernel)) (Block.ok.part holds3_16 0 2703 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_14 1810 2135) (Block.part data3_15 0 2215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 1810 2135 (by decide +kernel)) (Block.ok.part holds3_15 0 2215 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 1255 2690) (Block.part data3_14 0 1810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 1255 2690 (by decide +kernel)) (Block.ok.part holds3_14 0 1810 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 926 3019) (Block.part data3_13 0 1255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 926 3019 (by decide +kernel)) (Block.ok.part holds3_13 0 1255 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 596 3349) (Block.part data3_12 0 926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 596 3349 (by decide +kernel)) (Block.ok.part holds3_12 0 926 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 351 3594) (Block.part data3_11 0 596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 351 3594 (by decide +kernel)) (Block.ok.part holds3_11 0 596 (by decide +kernel)))
