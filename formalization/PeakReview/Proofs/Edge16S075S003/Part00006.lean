module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S075S003.Data

/-! Terminal root 16. The kernel checks every transition on 163,606 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075S003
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

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_0 2702 388)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 2702 388 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_0 1952 750)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1952 750 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1314 638)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1314 638 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 829 485)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 829 485 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 829)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 829 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.part data4_4 1742 1716)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 1742 1716 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_4 44 1698)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 44 1698 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_3 1618 1840) (Block.part data4_4 0 44))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1618 1840 (by decide +kernel)) (Block.ok.part holds4_4 0 44 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_2 3001 457) (Block.part data4_3 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3001 457 (by decide +kernel)) (Block.ok.part holds4_3 0 1618 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 1155 1846)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1155 1846 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 2740 718) (Block.part data4_2 0 1155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2740 718 (by decide +kernel)) (Block.ok.part holds4_2 0 1155 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1047 1693)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1047 1693 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 3116 341) (Block.part data4_1 0 1047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3116 341 (by decide +kernel)) (Block.ok.part holds4_1 0 1047 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1771 1345)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1771 1345 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1771)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1771 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.part data3_9 795 2874)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_9 795 2874 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_8 1613 2055) (Block.part data3_9 0 795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1613 2055 (by decide +kernel)) (Block.ok.part holds3_9 0 795 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_7 2312 1356) (Block.part data3_8 0 1613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2312 1356 (by decide +kernel)) (Block.ok.part holds3_8 0 1613 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_6 2739 929) (Block.part data3_7 0 2312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2739 929 (by decide +kernel)) (Block.ok.part holds3_7 0 2312 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 2969 699) (Block.part data3_6 0 2739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2969 699 (by decide +kernel)) (Block.ok.part holds3_6 0 2739 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 3399 270) (Block.part data3_5 0 2969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3399 270 (by decide +kernel)) (Block.ok.part holds3_5 0 2969 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_4 148 3251)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 148 3251 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 456 3212) (Block.part data3_4 0 148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 456 3212 (by decide +kernel)) (Block.ok.part holds3_4 0 148 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 1051 2617) (Block.part data3_3 0 456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1051 2617 (by decide +kernel)) (Block.ok.part holds3_3 0 456 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1828 1840) (Block.part data3_2 0 1051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1828 1840 (by decide +kernel)) (Block.ok.part holds3_2 0 1051 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2867 801) (Block.part data3_1 0 1828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2867 801 (by decide +kernel)) (Block.ok.part holds3_1 0 1828 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2867 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.part data2_11 217 3678)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_11 217 3678 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 515 3379) (Block.part data2_11 0 217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 515 3379 (by decide +kernel)) (Block.ok.part holds2_11 0 217 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 566 3328) (Block.part data2_10 0 515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 566 3328 (by decide +kernel)) (Block.ok.part holds2_10 0 515 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 510 3384) (Block.part data2_9 0 566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 510 3384 (by decide +kernel)) (Block.ok.part holds2_9 0 566 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 321 3574) (Block.part data2_8 0 510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 321 3574 (by decide +kernel)) (Block.ok.part holds2_8 0 510 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 80 3814) (Block.part data2_7 0 321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 80 3814 (by decide +kernel)) (Block.ok.part holds2_7 0 321 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 3689 205) (Block.add data2_5 (Block.part data2_6 0 80)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3689 205 (by decide +kernel)) (Block.ok.add holds2_5 (Block.ok.part holds2_6 0 80 (by decide +kernel))))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 3335 560) (Block.part data2_4 0 3689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3335 560 (by decide +kernel)) (Block.ok.part holds2_4 0 3689 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3211 683) (Block.part data2_3 0 3335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3211 683 (by decide +kernel)) (Block.ok.part holds2_3 0 3335 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3360 534) (Block.part data2_2 0 3211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3360 534 (by decide +kernel)) (Block.ok.part holds2_2 0 3211 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3656 238) (Block.part data2_1 0 3360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3656 238 (by decide +kernel)) (Block.ok.part holds2_1 0 3360 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3656)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3656 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 4000 26) data1_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 4000 26 (by decide +kernel)) holds1_11)

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_10 60 3940)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_10 60 3940 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 195 3831) (Block.part data1_10 0 60))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 195 3831 (by decide +kernel)) (Block.ok.part holds1_10 0 60 (by decide +kernel)))
