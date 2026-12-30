module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S023S001.Data

/-! Terminal root 16. The kernel checks every transition on 161,026 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1221 397)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1221 397 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 712 509)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 712 509 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 712)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 712 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_2 2354 1497)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 2354 1497 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_2 1082 1272)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1082 1272 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_1 3704 146) (Block.part data4_2 0 1082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3704 146 (by decide +kernel)) (Block.ok.part holds4_2 0 1082 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_1 2452 1252)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 2452 1252 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1048 1404)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1048 1404 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 3499 351) (Block.part data4_1 0 1048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3499 351 (by decide +kernel)) (Block.ok.part holds4_1 0 1048 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1756 1743)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1756 1743 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1756)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1756 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.part data3_7 1043 2532)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 1043 2532 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_6 2250 1325) (Block.part data3_7 0 1043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2250 1325 (by decide +kernel)) (Block.ok.part holds3_7 0 1043 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_5 3441 134) (Block.part data3_6 0 2250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3441 134 (by decide +kernel)) (Block.ok.part holds3_6 0 2250 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_5 1196 2245)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 1196 2245 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_4 2373 1202) (Block.part data3_5 0 1196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2373 1202 (by decide +kernel)) (Block.ok.part holds3_5 0 1196 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_3 3544 31) (Block.part data3_4 0 2373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3544 31 (by decide +kernel)) (Block.ok.part holds3_4 0 2373 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_3 1105 2439)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 1105 2439 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_2 2272 1303) (Block.part data3_3 0 1105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2272 1303 (by decide +kernel)) (Block.ok.part holds3_3 0 1105 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 3373 202) (Block.part data3_2 0 2272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3373 202 (by decide +kernel)) (Block.ok.part holds3_2 0 2272 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 957 2416)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 957 2416 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2158 1416) (Block.part data3_1 0 957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2158 1416 (by decide +kernel)) (Block.ok.part holds3_1 0 957 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2158)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2158 (by decide +kernel))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.part data2_11 206 3651)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_11 206 3651 (by decide +kernel))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_10 393 3463) (Block.part data2_11 0 206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 393 3463 (by decide +kernel)) (Block.ok.part holds2_11 0 206 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_9 662 3194) (Block.part data2_10 0 393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 662 3194 (by decide +kernel)) (Block.ok.part holds2_10 0 393 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_8 1103 2753) (Block.part data2_9 0 662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1103 2753 (by decide +kernel)) (Block.ok.part holds2_9 0 662 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_7 1610 2247) (Block.part data2_8 0 1103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1610 2247 (by decide +kernel)) (Block.ok.part holds2_8 0 1103 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 2097 1759) (Block.part data2_7 0 1610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2097 1759 (by decide +kernel)) (Block.ok.part holds2_7 0 1610 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 2597 1259) (Block.part data2_6 0 2097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2597 1259 (by decide +kernel)) (Block.ok.part holds2_6 0 2097 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 3162 694) (Block.part data2_5 0 2597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3162 694 (by decide +kernel)) (Block.ok.part holds2_5 0 2597 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_3 3772 85) (Block.part data2_4 0 3162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3772 85 (by decide +kernel)) (Block.ok.part holds2_4 0 3162 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_3 579 3193)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 579 3193 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 1313 2543) (Block.part data2_3 0 579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1313 2543 (by decide +kernel)) (Block.ok.part holds2_3 0 579 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2204 1652) (Block.part data2_2 0 1313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2204 1652 (by decide +kernel)) (Block.ok.part holds2_2 0 1313 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3054 802) (Block.part data2_1 0 2204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3054 802 (by decide +kernel)) (Block.ok.part holds2_1 0 2204 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3054)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3054 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_12 3274 581) data1_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 3274 581 (by decide +kernel)) holds1_13)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 2983 872) (Block.part data1_12 0 3274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 2983 872 (by decide +kernel)) (Block.ok.part holds1_12 0 3274 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 2675 1180) (Block.part data1_11 0 2983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 2675 1180 (by decide +kernel)) (Block.ok.part holds1_11 0 2983 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 2300 1555) (Block.part data1_10 0 2675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2300 1555 (by decide +kernel)) (Block.ok.part holds1_10 0 2675 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 1830 2025) (Block.part data1_9 0 2300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1830 2025 (by decide +kernel)) (Block.ok.part holds1_9 0 2300 (by decide +kernel)))
