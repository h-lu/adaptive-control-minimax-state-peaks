module

public import PeakReview.Proofs.Edge16S072S007.Part00020

/-! Terminal root 16. The kernel checks every transition on 164,992 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_24 3591 379) (Block.add data5_25 (Block.part data5_26 0 1037)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_24 3591 379 (by decide +kernel)) (Block.ok.add holds5_25 (Block.ok.part holds5_26 0 1037 (by decide +kernel))))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_23 2313 1656) (Block.part data5_24 0 3591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 2313 1656 (by decide +kernel)) (Block.ok.part holds5_24 0 3591 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_22 1118 2852) (Block.part data5_23 0 2313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 1118 2852 (by decide +kernel)) (Block.ok.part holds5_23 0 2313 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_20 3887 83) (Block.add data5_21 (Block.part data5_22 0 1118)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 3887 83 (by decide +kernel)) (Block.ok.add holds5_21 (Block.ok.part holds5_22 0 1118 (by decide +kernel))))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_19 2777 1192) (Block.part data5_20 0 3887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 2777 1192 (by decide +kernel)) (Block.ok.part holds5_20 0 3887 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_18 1720 2249) (Block.part data5_19 0 2777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 1720 2249 (by decide +kernel)) (Block.ok.part holds5_19 0 2777 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_17 782 3188) (Block.part data5_18 0 1720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 782 3188 (by decide +kernel)) (Block.ok.part holds5_18 0 1720 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 3825 145) (Block.add data5_16 (Block.part data5_17 0 782)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 3825 145 (by decide +kernel)) (Block.ok.add holds5_16 (Block.ok.part holds5_17 0 782 (by decide +kernel))))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 2893 1076) (Block.part data5_15 0 3825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 2893 1076 (by decide +kernel)) (Block.ok.part holds5_15 0 3825 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 1942 2028) (Block.part data5_14 0 2893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 1942 2028 (by decide +kernel)) (Block.ok.part holds5_14 0 2893 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 1037 2932) (Block.part data5_13 0 1942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 1037 2932 (by decide +kernel)) (Block.ok.part holds5_13 0 1942 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 147 3823) (Block.part data5_12 0 1037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 147 3823 (by decide +kernel)) (Block.ok.part holds5_12 0 1037 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 3172 797) (Block.add data5_10 (Block.part data5_11 0 147)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3172 797 (by decide +kernel)) (Block.ok.add holds5_10 (Block.ok.part holds5_11 0 147 (by decide +kernel))))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 2198 1772) (Block.part data5_9 0 3172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2198 1772 (by decide +kernel)) (Block.ok.part holds5_9 0 3172 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 1205 2764) (Block.part data5_8 0 2198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1205 2764 (by decide +kernel)) (Block.ok.part holds5_8 0 2198 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 347 3623) (Block.part data5_7 0 1205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 347 3623 (by decide +kernel)) (Block.ok.part holds5_7 0 1205 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 3423 547) (Block.add data5_5 (Block.part data5_6 0 347)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3423 547 (by decide +kernel)) (Block.ok.add holds5_5 (Block.ok.part holds5_6 0 347 (by decide +kernel))))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2502 1467) (Block.part data5_4 0 3423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2502 1467 (by decide +kernel)) (Block.ok.part holds5_4 0 3423 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1571 2399) (Block.part data5_3 0 2502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1571 2399 (by decide +kernel)) (Block.ok.part holds5_3 0 2502 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 763 3206) (Block.part data5_2 0 1571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 763 3206 (by decide +kernel)) (Block.ok.part holds5_2 0 1571 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 763 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_21 2690 1307) data4_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_21 2690 1307 (by decide +kernel)) holds4_22)

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_20 1350 2648) (Block.part data4_21 0 2690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 1350 2648 (by decide +kernel)) (Block.ok.part holds4_21 0 2690 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_19 156 3841) (Block.part data4_20 0 1350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 156 3841 (by decide +kernel)) (Block.ok.part holds4_20 0 1350 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_17 2985 1012) (Block.add data4_18 (Block.part data4_19 0 156)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 2985 1012 (by decide +kernel)) (Block.ok.add holds4_18 (Block.ok.part holds4_19 0 156 (by decide +kernel))))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_16 1973 2025) (Block.part data4_17 0 2985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 1973 2025 (by decide +kernel)) (Block.ok.part holds4_17 0 2985 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_15 785 3212) (Block.part data4_16 0 1973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 785 3212 (by decide +kernel)) (Block.ok.part holds4_16 0 1973 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 3592 406) (Block.add data4_14 (Block.part data4_15 0 785)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 3592 406 (by decide +kernel)) (Block.ok.add holds4_14 (Block.ok.part holds4_15 0 785 (by decide +kernel))))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_12 2419 1578) (Block.part data4_13 0 3592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 2419 1578 (by decide +kernel)) (Block.ok.part holds4_13 0 3592 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_11 1316 2682) (Block.part data4_12 0 2419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 1316 2682 (by decide +kernel)) (Block.ok.part holds4_12 0 2419 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_10 257 3740) (Block.part data4_11 0 1316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 257 3740 (by decide +kernel)) (Block.ok.part holds4_11 0 1316 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 3197 800) (Block.add data4_9 (Block.part data4_10 0 257)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3197 800 (by decide +kernel)) (Block.ok.add holds4_9 (Block.ok.part holds4_10 0 257 (by decide +kernel))))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 2182 1815) (Block.part data4_8 0 3197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2182 1815 (by decide +kernel)) (Block.ok.part holds4_8 0 3197 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 1112 2886) (Block.part data4_7 0 2182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1112 2886 (by decide +kernel)) (Block.ok.part holds4_7 0 2182 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_5 33 3964) (Block.part data4_6 0 1112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 33 3964 (by decide +kernel)) (Block.ok.part holds4_6 0 1112 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2969 1028) (Block.add data4_4 (Block.part data4_5 0 33)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2969 1028 (by decide +kernel)) (Block.ok.add holds4_4 (Block.ok.part holds4_5 0 33 (by decide +kernel))))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1926 2072) (Block.part data4_3 0 2969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1926 2072 (by decide +kernel)) (Block.ok.part holds4_3 0 2969 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 969 3028) (Block.part data4_2 0 1926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 969 3028 (by decide +kernel)) (Block.ok.part holds4_2 0 1926 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 969 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_16 2898 944) data3_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 2898 944 (by decide +kernel)) holds3_17)

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_15 2164 1678) (Block.part data3_16 0 2898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 2164 1678 (by decide +kernel)) (Block.ok.part holds3_16 0 2898 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_14 1410 2432) (Block.part data3_15 0 2164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 1410 2432 (by decide +kernel)) (Block.ok.part holds3_15 0 2164 (by decide +kernel)))
