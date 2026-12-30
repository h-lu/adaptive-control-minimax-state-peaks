module

public import PeakReview.Proofs.Edge16S107S000.Part00006

/-! Terminal root 16. The kernel checks every transition on 161,401 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2669 1272) (Block.part data6_1 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2669 1272 (by decide +kernel)) (Block.ok.part holds6_1 0 1560 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2669)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2669 (by decide +kernel))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.part data5_14 75 3908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_14 75 3908 (by decide +kernel))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_13 155 3828) (Block.part data5_14 0 75))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 155 3828 (by decide +kernel)) (Block.ok.part holds5_14 0 75 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_12 149 3834) (Block.part data5_13 0 155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 149 3834 (by decide +kernel)) (Block.ok.part holds5_13 0 155 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_10 3916 67) (Block.add data5_11 (Block.part data5_12 0 149)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3916 67 (by decide +kernel)) (Block.ok.add holds5_11 (Block.ok.part holds5_12 0 149 (by decide +kernel))))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_9 3707 276) (Block.part data5_10 0 3916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3707 276 (by decide +kernel)) (Block.ok.part holds5_10 0 3916 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_8 3485 498) (Block.part data5_9 0 3707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3485 498 (by decide +kernel)) (Block.ok.part holds5_9 0 3707 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_7 3368 615) (Block.part data5_8 0 3485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3368 615 (by decide +kernel)) (Block.ok.part holds5_8 0 3485 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_6 3280 703) (Block.part data5_7 0 3368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3280 703 (by decide +kernel)) (Block.ok.part holds5_7 0 3368 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 3217 766) (Block.part data5_6 0 3280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3217 766 (by decide +kernel)) (Block.ok.part holds5_6 0 3280 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 3101 882) (Block.part data5_5 0 3217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3101 882 (by decide +kernel)) (Block.ok.part holds5_5 0 3217 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 3013 970) (Block.part data5_4 0 3101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3013 970 (by decide +kernel)) (Block.ok.part holds5_4 0 3101 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 2984 999) (Block.part data5_3 0 3013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2984 999 (by decide +kernel)) (Block.ok.part holds5_3 0 3013 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 3021 962) (Block.part data5_2 0 2984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3021 962 (by decide +kernel)) (Block.ok.part holds5_2 0 2984 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3417 566) (Block.part data5_1 0 3021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3417 566 (by decide +kernel)) (Block.ok.part holds5_1 0 3021 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3417)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3417 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_13 3292 516) data4_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 3292 516 (by decide +kernel)) holds4_14)

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_12 2744 1065) (Block.part data4_13 0 3292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 2744 1065 (by decide +kernel)) (Block.ok.part holds4_13 0 3292 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 2100 1708) (Block.part data4_12 0 2744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 2100 1708 (by decide +kernel)) (Block.ok.part holds4_12 0 2744 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 1246 2562) (Block.part data4_11 0 2100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 1246 2562 (by decide +kernel)) (Block.ok.part holds4_11 0 2100 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 300 3509) (Block.part data4_10 0 1246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 300 3509 (by decide +kernel)) (Block.ok.part holds4_10 0 1246 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_7 3402 407) (Block.add data4_8 (Block.part data4_9 0 300)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3402 407 (by decide +kernel)) (Block.ok.add holds4_8 (Block.ok.part holds4_9 0 300 (by decide +kernel))))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 2757 1051) (Block.part data4_7 0 3402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2757 1051 (by decide +kernel)) (Block.ok.part holds4_7 0 3402 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 2191 1617) (Block.part data4_6 0 2757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2191 1617 (by decide +kernel)) (Block.ok.part holds4_6 0 2757 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 1529 2280) (Block.part data4_5 0 2191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1529 2280 (by decide +kernel)) (Block.ok.part holds4_5 0 2191 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 1032 2776) (Block.part data4_4 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1032 2776 (by decide +kernel)) (Block.ok.part holds4_4 0 1529 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 469 3340) (Block.part data4_3 0 1032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 469 3340 (by decide +kernel)) (Block.ok.part holds4_3 0 1032 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 114 3694) (Block.part data4_2 0 469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 114 3694 (by decide +kernel)) (Block.ok.part holds4_2 0 469 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 114 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.part data3_12 17 3787)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_12 17 3787 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_10 3754 50) (Block.add data3_11 (Block.part data3_12 0 17)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3754 50 (by decide +kernel)) (Block.ok.add holds3_11 (Block.ok.part holds3_12 0 17 (by decide +kernel))))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_9 3688 116) (Block.part data3_10 0 3754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3688 116 (by decide +kernel)) (Block.ok.part holds3_10 0 3754 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 3304 499) (Block.part data3_9 0 3688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3304 499 (by decide +kernel)) (Block.ok.part holds3_9 0 3688 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 2892 912) (Block.part data3_8 0 3304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2892 912 (by decide +kernel)) (Block.ok.part holds3_8 0 3304 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 2680 1124) (Block.part data3_7 0 2892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2680 1124 (by decide +kernel)) (Block.ok.part holds3_7 0 2892 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 2595 1209) (Block.part data3_6 0 2680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2595 1209 (by decide +kernel)) (Block.ok.part holds3_6 0 2680 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 2598 1205) (Block.part data3_5 0 2595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2598 1205 (by decide +kernel)) (Block.ok.part holds3_5 0 2595 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 2568 1236) (Block.part data3_4 0 2598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2568 1236 (by decide +kernel)) (Block.ok.part holds3_4 0 2598 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 2601 1203) (Block.part data3_3 0 2568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2601 1203 (by decide +kernel)) (Block.ok.part holds3_3 0 2568 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 2684 1120) (Block.part data3_2 0 2601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2684 1120 (by decide +kernel)) (Block.ok.part holds3_2 0 2601 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3110 693) (Block.part data3_1 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3110 693 (by decide +kernel)) (Block.ok.part holds3_1 0 2684 (by decide +kernel)))
