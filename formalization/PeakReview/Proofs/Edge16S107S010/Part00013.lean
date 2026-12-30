module

public import PeakReview.Proofs.Edge16S107S010.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,337 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_2 201 2451)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 201 2451 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 1553 2279) (Block.part data8_2 0 201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1553 2279 (by decide +kernel)) (Block.ok.part holds8_2 0 201 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2709 1122) (Block.part data8_1 0 1553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2709 1122 (by decide +kernel)) (Block.ok.part holds8_1 0 1553 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2709)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2709 (by decide +kernel))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.part data7_19 651 3360)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_19 651 3360 (by decide +kernel))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_18 1384 2627) (Block.part data7_19 0 651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 1384 2627 (by decide +kernel)) (Block.ok.part holds7_19 0 651 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_17 2181 1830) (Block.part data7_18 0 1384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 2181 1830 (by decide +kernel)) (Block.ok.part holds7_18 0 1384 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_16 2996 1014) (Block.part data7_17 0 2181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 2996 1014 (by decide +kernel)) (Block.ok.part holds7_17 0 2181 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_15 3581 430) (Block.part data7_16 0 2996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 3581 430 (by decide +kernel)) (Block.ok.part holds7_16 0 2996 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_14 3933 78) (Block.part data7_15 0 3581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 3933 78 (by decide +kernel)) (Block.ok.part holds7_15 0 3581 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.part data7_14 299 3634)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_14 299 3634 (by decide +kernel))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_13 771 3239) (Block.part data7_14 0 299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 771 3239 (by decide +kernel)) (Block.ok.part holds7_14 0 299 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_12 1414 2597) (Block.part data7_13 0 771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1414 2597 (by decide +kernel)) (Block.ok.part holds7_13 0 771 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_11 2025 1986) (Block.part data7_12 0 1414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 2025 1986 (by decide +kernel)) (Block.ok.part holds7_12 0 1414 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_10 2687 1323) (Block.part data7_11 0 2025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2687 1323 (by decide +kernel)) (Block.ok.part holds7_11 0 2025 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_9 3306 705) (Block.part data7_10 0 2687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3306 705 (by decide +kernel)) (Block.ok.part holds7_10 0 2687 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_8 3943 68) (Block.part data7_9 0 3306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3943 68 (by decide +kernel)) (Block.ok.part holds7_9 0 3306 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.part data7_8 703 3240)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_8 703 3240 (by decide +kernel))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 1598 2413) (Block.part data7_8 0 703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1598 2413 (by decide +kernel)) (Block.ok.part holds7_8 0 703 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 2431 1579) (Block.part data7_7 0 1598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2431 1579 (by decide +kernel)) (Block.ok.part holds7_7 0 1598 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 3307 704) (Block.part data7_6 0 2431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3307 704 (by decide +kernel)) (Block.ok.part holds7_6 0 2431 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_5 12 3295)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 12 3295 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 710 3301) (Block.part data7_5 0 12))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 710 3301 (by decide +kernel)) (Block.ok.part holds7_5 0 12 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 1407 2603) (Block.part data7_4 0 710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1407 2603 (by decide +kernel)) (Block.ok.part holds7_4 0 710 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 2122 1889) (Block.part data7_3 0 1407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2122 1889 (by decide +kernel)) (Block.ok.part holds7_3 0 1407 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2842 1169) (Block.part data7_2 0 2122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2842 1169 (by decide +kernel)) (Block.ok.part holds7_2 0 2122 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3482 528) (Block.part data7_1 0 2842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3482 528 (by decide +kernel)) (Block.ok.part holds7_1 0 2842 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3482)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3482 (by decide +kernel))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_22 3748 120) data6_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3748 120 (by decide +kernel)) holds6_23)

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_21 3680 188) (Block.part data6_22 0 3748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 3680 188 (by decide +kernel)) (Block.ok.part holds6_22 0 3748 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_20 3646 222) (Block.part data6_21 0 3680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 3646 222 (by decide +kernel)) (Block.ok.part holds6_21 0 3680 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_19 3519 349) (Block.part data6_20 0 3646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 3519 349 (by decide +kernel)) (Block.ok.part holds6_20 0 3646 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_18 3203 665) (Block.part data6_19 0 3519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 3203 665 (by decide +kernel)) (Block.ok.part holds6_19 0 3519 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_17 2923 945) (Block.part data6_18 0 3203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 2923 945 (by decide +kernel)) (Block.ok.part holds6_18 0 3203 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_16 2598 1270) (Block.part data6_17 0 2923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 2598 1270 (by decide +kernel)) (Block.ok.part holds6_17 0 2923 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_15 2191 1677) (Block.part data6_16 0 2598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 2191 1677 (by decide +kernel)) (Block.ok.part holds6_16 0 2598 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_14 1919 1949) (Block.part data6_15 0 2191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 1919 1949 (by decide +kernel)) (Block.ok.part holds6_15 0 2191 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_13 1716 2152) (Block.part data6_14 0 1919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 1716 2152 (by decide +kernel)) (Block.ok.part holds6_14 0 1919 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_12 1614 2254) (Block.part data6_13 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 1614 2254 (by decide +kernel)) (Block.ok.part holds6_13 0 1716 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_11 1310 2558) (Block.part data6_12 0 1614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1310 2558 (by decide +kernel)) (Block.ok.part holds6_12 0 1614 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_10 1055 2813) (Block.part data6_11 0 1310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1055 2813 (by decide +kernel)) (Block.ok.part holds6_11 0 1310 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 938 2930) (Block.part data6_10 0 1055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 938 2930 (by decide +kernel)) (Block.ok.part holds6_10 0 1055 (by decide +kernel)))
