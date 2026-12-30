module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S081S002.Data

/-! Terminal root 16. The kernel checks every transition on 159,601 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081S002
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

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1815 819)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1815 819 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 964 851)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 964 851 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 964)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 964 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 1415 1423)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1415 1423 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 2697 141) (Block.part data4_2 0 1415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2697 141 (by decide +kernel)) (Block.ok.part holds4_2 0 1415 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1154 1543)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1154 1543 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 2686 151) (Block.part data4_1 0 1154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2686 151 (by decide +kernel)) (Block.ok.part holds4_1 0 1154 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1425 1261)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1425 1261 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1425)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1425 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.part data3_5 1212 2197)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 1212 2197 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_4 2279 1129) (Block.part data3_5 0 1212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2279 1129 (by decide +kernel)) (Block.ok.part holds3_5 0 1212 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_3 3292 116) (Block.part data3_4 0 2279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3292 116 (by decide +kernel)) (Block.ok.part holds3_4 0 2279 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_3 1038 2254)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 1038 2254 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 2403 1006) (Block.part data3_3 0 1038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2403 1006 (by decide +kernel)) (Block.ok.part holds3_3 0 1038 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 382 2021)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 382 2021 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 1736 1672) (Block.part data3_2 0 382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1736 1672 (by decide +kernel)) (Block.ok.part holds3_2 0 382 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_0 3319 89) (Block.part data3_1 0 1736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3319 89 (by decide +kernel)) (Block.ok.part holds3_1 0 1736 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 1595 1724)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1595 1724 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1595)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1595 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.part data2_9 436 3484)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_9 436 3484 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_8 828 3092) (Block.part data2_9 0 436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 828 3092 (by decide +kernel)) (Block.ok.part holds2_9 0 436 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_7 1216 2703) (Block.part data2_8 0 828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1216 2703 (by decide +kernel)) (Block.ok.part holds2_8 0 828 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_6 1743 2177) (Block.part data2_7 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1743 2177 (by decide +kernel)) (Block.ok.part holds2_7 0 1216 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 2301 1618) (Block.part data2_6 0 1743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2301 1618 (by decide +kernel)) (Block.ok.part holds2_6 0 1743 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 2863 1057) (Block.part data2_5 0 2301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2863 1057 (by decide +kernel)) (Block.ok.part holds2_5 0 2301 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_3 3611 309) (Block.part data2_4 0 2863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3611 309 (by decide +kernel)) (Block.ok.part holds2_4 0 2863 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.part data2_3 463 3148)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_3 463 3148 (by decide +kernel))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 1197 2722) (Block.part data2_3 0 463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1197 2722 (by decide +kernel)) (Block.ok.part holds2_3 0 463 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2047 1873) (Block.part data2_2 0 1197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2047 1873 (by decide +kernel)) (Block.ok.part holds2_2 0 1197 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2833 1086) (Block.part data2_1 0 2047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2833 1086 (by decide +kernel)) (Block.ok.part holds2_1 0 2047 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2833)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2833 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_11 176 3751)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_11 176 3751 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_10 293 3633) (Block.part data1_11 0 176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 293 3633 (by decide +kernel)) (Block.ok.part holds1_11 0 176 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_9 317 3610) (Block.part data1_10 0 293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 317 3610 (by decide +kernel)) (Block.ok.part holds1_10 0 293 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 469 3457) (Block.part data1_9 0 317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 469 3457 (by decide +kernel)) (Block.ok.part holds1_9 0 317 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 513 3414) (Block.part data1_8 0 469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 513 3414 (by decide +kernel)) (Block.ok.part holds1_8 0 469 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 676 3250) (Block.part data1_7 0 513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 676 3250 (by decide +kernel)) (Block.ok.part holds1_7 0 513 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 859 3068) (Block.part data1_6 0 676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 859 3068 (by decide +kernel)) (Block.ok.part holds1_6 0 676 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 1125 2801) (Block.part data1_5 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1125 2801 (by decide +kernel)) (Block.ok.part holds1_5 0 859 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 1608 2319) (Block.part data1_4 0 1125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1608 2319 (by decide +kernel)) (Block.ok.part holds1_4 0 1125 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1978 1948) (Block.part data1_3 0 1608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1978 1948 (by decide +kernel)) (Block.ok.part holds1_3 0 1608 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2642 1285) (Block.part data1_2 0 1978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2642 1285 (by decide +kernel)) (Block.ok.part holds1_2 0 1978 (by decide +kernel)))
