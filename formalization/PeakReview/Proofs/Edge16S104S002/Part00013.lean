module

public import PeakReview.Proofs.Edge16S104S002.Part00006

/-! Terminal root 16. The kernel checks every transition on 160,320 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 1407 2599) (Block.part data4_7 0 1054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1407 2599 (by decide +kernel)) (Block.ok.part holds4_7 0 1054 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 1691 2316) (Block.part data4_6 0 1407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1691 2316 (by decide +kernel)) (Block.ok.part holds4_6 0 1407 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 1916 2091) (Block.part data4_5 0 1691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1916 2091 (by decide +kernel)) (Block.ok.part holds4_5 0 1691 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 2297 1709) (Block.part data4_4 0 1916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2297 1709 (by decide +kernel)) (Block.ok.part holds4_4 0 1916 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2708 1299) (Block.part data4_3 0 2297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2708 1299 (by decide +kernel)) (Block.ok.part holds4_3 0 2297 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3031 976) (Block.part data4_2 0 2708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3031 976 (by decide +kernel)) (Block.ok.part holds4_2 0 2708 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3486 520) (Block.part data4_1 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3486 520 (by decide +kernel)) (Block.ok.part holds4_1 0 3031 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3486)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3486 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_10 54 3764)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_10 54 3764 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 167 3650) (Block.part data3_10 0 54))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 167 3650 (by decide +kernel)) (Block.ok.part holds3_10 0 54 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 271 3546) (Block.part data3_9 0 167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 271 3546 (by decide +kernel)) (Block.ok.part holds3_9 0 167 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 384 3433) (Block.part data3_8 0 271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 384 3433 (by decide +kernel)) (Block.ok.part holds3_8 0 271 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 408 3409) (Block.part data3_7 0 384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 408 3409 (by decide +kernel)) (Block.ok.part holds3_7 0 384 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 331 3487) (Block.part data3_6 0 408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 331 3487 (by decide +kernel)) (Block.ok.part holds3_6 0 408 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 302 3515) (Block.part data3_5 0 331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 302 3515 (by decide +kernel)) (Block.ok.part holds3_5 0 331 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 220 3597) (Block.part data3_4 0 302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 220 3597 (by decide +kernel)) (Block.ok.part holds3_4 0 302 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 55 3762) (Block.part data3_3 0 220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 55 3762 (by decide +kernel)) (Block.ok.part holds3_3 0 220 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3783 34) (Block.add data3_1 (Block.part data3_2 0 55)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3783 34 (by decide +kernel)) (Block.ok.add holds3_1 (Block.ok.part holds3_2 0 55 (by decide +kernel))))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3783)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3783 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.part data2_10 228 3639)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 228 3639 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 515 3352) (Block.part data2_10 0 228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 515 3352 (by decide +kernel)) (Block.ok.part holds2_10 0 228 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 959 2908) (Block.part data2_9 0 515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 959 2908 (by decide +kernel)) (Block.ok.part holds2_9 0 515 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 1316 2551) (Block.part data2_8 0 959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1316 2551 (by decide +kernel)) (Block.ok.part holds2_8 0 959 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 1615 2252) (Block.part data2_7 0 1316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1615 2252 (by decide +kernel)) (Block.ok.part holds2_7 0 1316 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1829 2038) (Block.part data2_6 0 1615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1829 2038 (by decide +kernel)) (Block.ok.part holds2_6 0 1615 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 2162 1705) (Block.part data2_5 0 1829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2162 1705 (by decide +kernel)) (Block.ok.part holds2_5 0 1829 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 2485 1382) (Block.part data2_4 0 2162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2485 1382 (by decide +kernel)) (Block.ok.part holds2_4 0 2162 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2896 971) (Block.part data2_3 0 2485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2896 971 (by decide +kernel)) (Block.ok.part holds2_3 0 2485 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3364 503) (Block.part data2_2 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3364 503 (by decide +kernel)) (Block.ok.part holds2_2 0 2896 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3578 289) (Block.part data2_1 0 3364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3578 289 (by decide +kernel)) (Block.ok.part holds2_1 0 3364 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3578 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_11 123 3718)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_11 123 3718 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 227 3614) (Block.part data1_11 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 227 3614 (by decide +kernel)) (Block.ok.part holds1_11 0 123 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 517 3324) (Block.part data1_10 0 227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 517 3324 (by decide +kernel)) (Block.ok.part holds1_10 0 227 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 775 3066) (Block.part data1_9 0 517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 775 3066 (by decide +kernel)) (Block.ok.part holds1_9 0 517 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 1142 2699) (Block.part data1_8 0 775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1142 2699 (by decide +kernel)) (Block.ok.part holds1_8 0 775 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 1600 2241) (Block.part data1_7 0 1142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1600 2241 (by decide +kernel)) (Block.ok.part holds1_7 0 1142 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 1947 1894) (Block.part data1_6 0 1600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1947 1894 (by decide +kernel)) (Block.ok.part holds1_6 0 1600 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 2280 1561) (Block.part data1_5 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2280 1561 (by decide +kernel)) (Block.ok.part holds1_5 0 1947 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 2658 1183) (Block.part data1_4 0 2280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2658 1183 (by decide +kernel)) (Block.ok.part holds1_4 0 2280 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 2953 888) (Block.part data1_3 0 2658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2953 888 (by decide +kernel)) (Block.ok.part holds1_3 0 2658 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3241 600) (Block.part data1_2 0 2953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3241 600 (by decide +kernel)) (Block.ok.part holds1_2 0 2953 (by decide +kernel)))
