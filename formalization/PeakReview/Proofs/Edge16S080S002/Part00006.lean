module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S080S002.Data

/-! Terminal root 16. The kernel checks every transition on 151,870 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_0 2090 439)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 2090 439 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_0 1667 423)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1667 423 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_0 1218 449)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1218 449 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 582 636)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 582 636 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 582)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 582 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_4 1644 2217)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 1644 2217 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_3 3603 258) (Block.part data3_4 0 1644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3603 258 (by decide +kernel)) (Block.ok.part holds3_4 0 1644 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_3 1798 1805)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 1798 1805 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.part data3_3 287 1511)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 287 1511 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_2 2545 1315) (Block.part data3_3 0 287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2545 1315 (by decide +kernel)) (Block.ok.part holds3_3 0 287 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_2 851 1694)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 851 1694 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_1 3068 793) (Block.part data3_2 0 851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3068 793 (by decide +kernel)) (Block.ok.part holds3_2 0 851 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_1 1486 1582)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 1486 1582 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_0 3611 249) (Block.part data3_1 0 1486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3611 249 (by decide +kernel)) (Block.ok.part holds3_1 0 1486 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 1777 1834)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1777 1834 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1777)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1777 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.part data2_10 11 3665)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 11 3665 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 117 3559) (Block.part data2_10 0 11))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 117 3559 (by decide +kernel)) (Block.ok.part holds2_10 0 11 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 179 3497) (Block.part data2_9 0 117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 179 3497 (by decide +kernel)) (Block.ok.part holds2_9 0 117 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 442 3234) (Block.part data2_8 0 179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 442 3234 (by decide +kernel)) (Block.ok.part holds2_8 0 179 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 710 2966) (Block.part data2_7 0 442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 710 2966 (by decide +kernel)) (Block.ok.part holds2_7 0 442 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 985 2691) (Block.part data2_6 0 710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 985 2691 (by decide +kernel)) (Block.ok.part holds2_6 0 710 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1352 2324) (Block.part data2_5 0 985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1352 2324 (by decide +kernel)) (Block.ok.part holds2_5 0 985 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1750 1926) (Block.part data2_4 0 1352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1750 1926 (by decide +kernel)) (Block.ok.part holds2_4 0 1352 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2251 1425) (Block.part data2_3 0 1750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2251 1425 (by decide +kernel)) (Block.ok.part holds2_3 0 1750 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2684 992) (Block.part data2_2 0 2251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2684 992 (by decide +kernel)) (Block.ok.part holds2_2 0 2251 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3192 483) (Block.part data2_1 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3192 483 (by decide +kernel)) (Block.ok.part holds2_1 0 2684 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3192)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3192 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 3513 335) data1_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3513 335 (by decide +kernel)) holds1_11)

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 3095 753) (Block.part data1_10 0 3513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3095 753 (by decide +kernel)) (Block.ok.part holds1_10 0 3513 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 2625 1223) (Block.part data1_9 0 3095))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2625 1223 (by decide +kernel)) (Block.ok.part holds1_9 0 3095 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 2054 1794) (Block.part data1_8 0 2625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 2054 1794 (by decide +kernel)) (Block.ok.part holds1_8 0 2625 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 1615 2232) (Block.part data1_7 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1615 2232 (by decide +kernel)) (Block.ok.part holds1_7 0 2054 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 1274 2574) (Block.part data1_6 0 1615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1274 2574 (by decide +kernel)) (Block.ok.part holds1_6 0 1615 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 836 3012) (Block.part data1_5 0 1274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 836 3012 (by decide +kernel)) (Block.ok.part holds1_5 0 1274 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 545 3303) (Block.part data1_4 0 836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 545 3303 (by decide +kernel)) (Block.ok.part holds1_4 0 836 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 220 3628) (Block.part data1_3 0 545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 220 3628 (by decide +kernel)) (Block.ok.part holds1_3 0 545 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 35 3813) (Block.part data1_2 0 220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 35 3813 (by decide +kernel)) (Block.ok.part holds1_2 0 220 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 35))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 35 (by decide +kernel)))
