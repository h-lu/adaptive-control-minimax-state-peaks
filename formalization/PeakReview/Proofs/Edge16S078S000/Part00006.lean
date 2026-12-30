module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S078S000.Data

/-! Terminal root 16. The kernel checks every transition on 155,615 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_0 2172 1296)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 2172 1296 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 931 1241)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 931 1241 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 931)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 931 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_2 1749 1886)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1749 1886 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_2 109 1640)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 109 1640 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_1 2176 1458) (Block.part data5_2 0 109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2176 1458 (by decide +kernel)) (Block.ok.part holds5_2 0 109 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 678 1498)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 678 1498 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 2743 891) (Block.part data5_1 0 678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2743 891 (by decide +kernel)) (Block.ok.part holds5_1 0 678 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1329 1414)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1329 1414 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1329)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1329 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_6 155 3321)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_6 155 3321 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 344 3131) (Block.part data4_6 0 155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 344 3131 (by decide +kernel)) (Block.ok.part holds4_6 0 155 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 501 2974) (Block.part data4_5 0 344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 501 2974 (by decide +kernel)) (Block.ok.part holds4_5 0 344 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 789 2687) (Block.part data4_4 0 501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 789 2687 (by decide +kernel)) (Block.ok.part holds4_4 0 501 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1220 2255) (Block.part data4_3 0 789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1220 2255 (by decide +kernel)) (Block.ok.part holds4_3 0 789 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 1623 1852) (Block.part data4_2 0 1220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1623 1852 (by decide +kernel)) (Block.ok.part holds4_2 0 1220 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2360 1115) (Block.part data4_1 0 1623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2360 1115 (by decide +kernel)) (Block.ok.part holds4_1 0 1623 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2360)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2360 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_7 84 3761)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 84 3761 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 239 3605) (Block.part data3_7 0 84))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 239 3605 (by decide +kernel)) (Block.ok.part holds3_7 0 84 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 197 3648) (Block.part data3_6 0 239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 197 3648 (by decide +kernel)) (Block.ok.part holds3_6 0 239 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 148 3696) (Block.part data3_5 0 197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 148 3696 (by decide +kernel)) (Block.ok.part holds3_5 0 197 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 292 3552) (Block.part data3_4 0 148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 292 3552 (by decide +kernel)) (Block.ok.part holds3_4 0 148 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 636 3209) (Block.part data3_3 0 292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 636 3209 (by decide +kernel)) (Block.ok.part holds3_3 0 292 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1374 2470) (Block.part data3_2 0 636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1374 2470 (by decide +kernel)) (Block.ok.part holds3_2 0 636 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2458 1386) (Block.part data3_1 0 1374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2458 1386 (by decide +kernel)) (Block.ok.part holds3_1 0 1374 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2458)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2458 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.part data2_8 626 3073)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_8 626 3073 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_7 1079 2620) (Block.part data2_8 0 626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1079 2620 (by decide +kernel)) (Block.ok.part holds2_8 0 626 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 1213 2486) (Block.part data2_7 0 1079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1213 2486 (by decide +kernel)) (Block.ok.part holds2_7 0 1079 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 1430 2269) (Block.part data2_6 0 1213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1430 2269 (by decide +kernel)) (Block.ok.part holds2_6 0 1213 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 1861 1837) (Block.part data2_5 0 1430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1861 1837 (by decide +kernel)) (Block.ok.part holds2_5 0 1430 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_3 2399 1300) (Block.part data2_4 0 1861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2399 1300 (by decide +kernel)) (Block.ok.part holds2_4 0 1861 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 2991 708) (Block.part data2_3 0 2399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2991 708 (by decide +kernel)) (Block.ok.part holds2_3 0 2399 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_2 208 2783)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 208 2783 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 1159 2540) (Block.part data2_2 0 208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1159 2540 (by decide +kernel)) (Block.ok.part holds2_2 0 208 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2400 1298) (Block.part data2_1 0 1159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2400 1298 (by decide +kernel)) (Block.ok.part holds2_1 0 1159 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2400)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2400 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_10 451 3269)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_10 451 3269 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_9 1056 2664) (Block.part data1_10 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1056 2664 (by decide +kernel)) (Block.ok.part holds1_10 0 451 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_8 1486 2234) (Block.part data1_9 0 1056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1486 2234 (by decide +kernel)) (Block.ok.part holds1_9 0 1056 (by decide +kernel)))
