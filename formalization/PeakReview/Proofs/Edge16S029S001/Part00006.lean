module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S029S001.Data

/-! Terminal root 16. The kernel checks every transition on 165,634 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029S001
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

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_0 2126 634)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 2126 634 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_0 1379 747)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1379 747 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 530 849)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 530 849 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 530)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 530 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_3 1793 1484)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 1793 1484 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_3 234 1559)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 234 1559 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_2 1827 1449) (Block.part data5_3 0 234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1827 1449 (by decide +kernel)) (Block.ok.part holds5_3 0 234 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_1 3228 49) (Block.part data5_2 0 1827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3228 49 (by decide +kernel)) (Block.ok.part holds5_2 0 1827 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_1 1505 1723)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1505 1723 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 354 1151)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 354 1151 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 2588 688) (Block.part data5_1 0 354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2588 688 (by decide +kernel)) (Block.ok.part holds5_1 0 354 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1307 1281)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1307 1281 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1307)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1307 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.part data4_8 994 2873)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_8 994 2873 (by decide +kernel))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_7 1837 2030) (Block.part data4_8 0 994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1837 2030 (by decide +kernel)) (Block.ok.part holds4_8 0 994 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_6 2770 1096) (Block.part data4_7 0 1837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2770 1096 (by decide +kernel)) (Block.ok.part holds4_7 0 1837 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_5 3605 262) (Block.part data4_6 0 2770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3605 262 (by decide +kernel)) (Block.ok.part holds4_6 0 2770 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_5 511 3094)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 511 3094 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_4 1534 2333) (Block.part data4_5 0 511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1534 2333 (by decide +kernel)) (Block.ok.part holds4_5 0 511 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_3 2897 969) (Block.part data4_4 0 1534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2897 969 (by decide +kernel)) (Block.ok.part holds4_4 0 1534 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_3 561 2336)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 561 2336 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 2062 1805) (Block.part data4_3 0 561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2062 1805 (by decide +kernel)) (Block.ok.part holds4_3 0 561 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 3390 477) (Block.part data4_2 0 2062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3390 477 (by decide +kernel)) (Block.ok.part holds4_2 0 2062 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 696 2694)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 696 2694 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2121 1745) (Block.part data4_1 0 696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2121 1745 (by decide +kernel)) (Block.ok.part holds4_1 0 696 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2121)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2121 (by decide +kernel))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_11 4013 2) data3_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 4013 2 (by decide +kernel)) holds3_12)

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.part data3_11 17 3996)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_11 17 3996 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_10 146 3869) (Block.part data3_11 0 17))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 146 3869 (by decide +kernel)) (Block.ok.part holds3_11 0 17 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_9 261 3754) (Block.part data3_10 0 146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 261 3754 (by decide +kernel)) (Block.ok.part holds3_10 0 146 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_8 424 3591) (Block.part data3_9 0 261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 424 3591 (by decide +kernel)) (Block.ok.part holds3_9 0 261 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_7 794 3221) (Block.part data3_8 0 424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 794 3221 (by decide +kernel)) (Block.ok.part holds3_8 0 424 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_6 1399 2616) (Block.part data3_7 0 794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 1399 2616 (by decide +kernel)) (Block.ok.part holds3_7 0 794 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 2073 1942) (Block.part data3_6 0 1399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2073 1942 (by decide +kernel)) (Block.ok.part holds3_6 0 1399 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 2745 1270) (Block.part data3_5 0 2073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2745 1270 (by decide +kernel)) (Block.ok.part holds3_5 0 2073 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 3420 595) (Block.part data3_4 0 2745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3420 595 (by decide +kernel)) (Block.ok.part holds3_4 0 2745 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_3 77 3343)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 77 3343 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 886 3129) (Block.part data3_3 0 77))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 886 3129 (by decide +kernel)) (Block.ok.part holds3_3 0 77 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1616 2399) (Block.part data3_2 0 886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1616 2399 (by decide +kernel)) (Block.ok.part holds3_2 0 886 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2596 1419) (Block.part data3_1 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2596 1419 (by decide +kernel)) (Block.ok.part holds3_1 0 1616 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2596)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2596 (by decide +kernel))

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_13 3188 714) data2_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3188 714 (by decide +kernel)) holds2_14)
