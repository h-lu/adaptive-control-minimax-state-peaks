module

public import PeakReview.Proofs.Edge16S101S004.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,415 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.part data7_23 25 3975)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_23 25 3975 (by decide +kernel))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_22 47 3952) (Block.part data7_23 0 25))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 47 3952 (by decide +kernel)) (Block.ok.part holds7_23 0 25 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_21 156 3843) (Block.part data7_22 0 47))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 156 3843 (by decide +kernel)) (Block.ok.part holds7_22 0 47 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_20 305 3694) (Block.part data7_21 0 156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 305 3694 (by decide +kernel)) (Block.ok.part holds7_21 0 156 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_19 331 3668) (Block.part data7_20 0 305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 331 3668 (by decide +kernel)) (Block.ok.part holds7_20 0 305 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_18 444 3555) (Block.part data7_19 0 331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 444 3555 (by decide +kernel)) (Block.ok.part holds7_19 0 331 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_17 249 3751) (Block.part data7_18 0 444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 249 3751 (by decide +kernel)) (Block.ok.part holds7_18 0 444 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_16 108 3891) (Block.part data7_17 0 249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 108 3891 (by decide +kernel)) (Block.ok.part holds7_17 0 249 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_14 3942 57) (Block.add data7_15 (Block.part data7_16 0 108)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 3942 57 (by decide +kernel)) (Block.ok.add holds7_15 (Block.ok.part holds7_16 0 108 (by decide +kernel))))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_13 3736 263) (Block.part data7_14 0 3942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 3736 263 (by decide +kernel)) (Block.ok.part holds7_14 0 3942 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_12 3604 395) (Block.part data7_13 0 3736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 3604 395 (by decide +kernel)) (Block.ok.part holds7_13 0 3736 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_11 3346 654) (Block.part data7_12 0 3604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 3346 654 (by decide +kernel)) (Block.ok.part holds7_12 0 3604 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_10 3115 884) (Block.part data7_11 0 3346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 3115 884 (by decide +kernel)) (Block.ok.part holds7_11 0 3346 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_9 3022 977) (Block.part data7_10 0 3115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3022 977 (by decide +kernel)) (Block.ok.part holds7_10 0 3115 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_8 2821 1178) (Block.part data7_9 0 3022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2821 1178 (by decide +kernel)) (Block.ok.part holds7_9 0 3022 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_7 2685 1314) (Block.part data7_8 0 2821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2685 1314 (by decide +kernel)) (Block.ok.part holds7_8 0 2821 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_6 2640 1359) (Block.part data7_7 0 2685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2640 1359 (by decide +kernel)) (Block.ok.part holds7_7 0 2685 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 2764 1236) (Block.part data7_6 0 2640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2764 1236 (by decide +kernel)) (Block.ok.part holds7_6 0 2640 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 2698 1301) (Block.part data7_5 0 2764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2698 1301 (by decide +kernel)) (Block.ok.part holds7_5 0 2764 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 2768 1231) (Block.part data7_4 0 2698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2768 1231 (by decide +kernel)) (Block.ok.part holds7_4 0 2698 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 3108 891) (Block.part data7_3 0 2768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3108 891 (by decide +kernel)) (Block.ok.part holds7_3 0 2768 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 3397 602) (Block.part data7_2 0 3108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3397 602 (by decide +kernel)) (Block.ok.part holds7_2 0 3108 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3727 272) (Block.part data7_1 0 3397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3727 272 (by decide +kernel)) (Block.ok.part holds7_1 0 3397 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3727)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3727 (by decide +kernel))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_22 3163 791) data6_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3163 791 (by decide +kernel)) holds6_23)

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_21 2393 1561) (Block.part data6_22 0 3163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 2393 1561 (by decide +kernel)) (Block.ok.part holds6_22 0 3163 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_20 1542 2412) (Block.part data6_21 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 1542 2412 (by decide +kernel)) (Block.ok.part holds6_21 0 2393 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_19 777 3177) (Block.part data6_20 0 1542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 777 3177 (by decide +kernel)) (Block.ok.part holds6_20 0 1542 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 3862 92) (Block.add data6_18 (Block.part data6_19 0 777)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 3862 92 (by decide +kernel)) (Block.ok.add holds6_18 (Block.ok.part holds6_19 0 777 (by decide +kernel))))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 2931 1023) (Block.part data6_17 0 3862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 2931 1023 (by decide +kernel)) (Block.ok.part holds6_17 0 3862 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_15 1978 1976) (Block.part data6_16 0 2931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 1978 1976 (by decide +kernel)) (Block.ok.part holds6_16 0 2931 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_14 1173 2781) (Block.part data6_15 0 1978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 1173 2781 (by decide +kernel)) (Block.ok.part holds6_15 0 1978 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_13 514 3440) (Block.part data6_14 0 1173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 514 3440 (by decide +kernel)) (Block.ok.part holds6_14 0 1173 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 3748 206) (Block.add data6_12 (Block.part data6_13 0 514)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 3748 206 (by decide +kernel)) (Block.ok.add holds6_12 (Block.ok.part holds6_13 0 514 (by decide +kernel))))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 3031 923) (Block.part data6_11 0 3748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 3031 923 (by decide +kernel)) (Block.ok.part holds6_11 0 3748 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 2268 1686) (Block.part data6_10 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 2268 1686 (by decide +kernel)) (Block.ok.part holds6_10 0 3031 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 1560 2394) (Block.part data6_9 0 2268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1560 2394 (by decide +kernel)) (Block.ok.part holds6_9 0 2268 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 819 3135) (Block.part data6_8 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 819 3135 (by decide +kernel)) (Block.ok.part holds6_8 0 1560 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_6 30 3924) (Block.part data6_7 0 819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 30 3924 (by decide +kernel)) (Block.ok.part holds6_7 0 819 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 3262 692) (Block.add data6_5 (Block.part data6_6 0 30)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3262 692 (by decide +kernel)) (Block.ok.add holds6_5 (Block.ok.part holds6_6 0 30 (by decide +kernel))))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 2506 1448) (Block.part data6_4 0 3262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2506 1448 (by decide +kernel)) (Block.ok.part holds6_4 0 3262 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1732 2222) (Block.part data6_3 0 2506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1732 2222 (by decide +kernel)) (Block.ok.part holds6_3 0 2506 (by decide +kernel)))
