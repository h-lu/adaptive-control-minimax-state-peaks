module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S023S003.Data

/-! Terminal root 16. The kernel checks every transition on 161,823 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023S003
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

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 409 477)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 409 477 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 409)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 409 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_1 1720 665)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 1720 665 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_1 731 989)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 731 989 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_0 1876 508) (Block.part data6_1 0 731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1876 508 (by decide +kernel)) (Block.ok.part holds6_1 0 731 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 871 1005)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 871 1005 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 871)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 871 (by decide +kernel))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.part data5_4 2415 1564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 2415 1564 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.part data5_4 542 1873)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 542 1873 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_3 2885 1093) (Block.part data5_4 0 542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2885 1093 (by decide +kernel)) (Block.ok.part holds5_4 0 542 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_3 1266 1619)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 1266 1619 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_2 3326 653) (Block.part data5_3 0 1266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3326 653 (by decide +kernel)) (Block.ok.part holds5_3 0 1266 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_2 1371 1955)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1371 1955 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_1 3436 542) (Block.part data5_2 0 1371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3436 542 (by decide +kernel)) (Block.ok.part holds5_2 0 1371 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_1 1779 1657)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1779 1657 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 337 1442)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 337 1442 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 2835 1143) (Block.part data5_1 0 337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2835 1143 (by decide +kernel)) (Block.ok.part holds5_1 0 337 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 1475 1360)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1475 1360 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1475)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1475 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.part data4_11 830 2962)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_11 830 2962 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_10 1360 2431) (Block.part data4_11 0 830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 1360 2431 (by decide +kernel)) (Block.ok.part holds4_11 0 830 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_9 2058 1733) (Block.part data4_10 0 1360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2058 1733 (by decide +kernel)) (Block.ok.part holds4_10 0 1360 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_8 2829 962) (Block.part data4_9 0 2058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2829 962 (by decide +kernel)) (Block.ok.part holds4_9 0 2058 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_7 3457 334) (Block.part data4_8 0 2829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3457 334 (by decide +kernel)) (Block.ok.part holds4_8 0 2829 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.part data4_7 337 3120)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 337 3120 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 1005 2786) (Block.part data4_7 0 337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1005 2786 (by decide +kernel)) (Block.ok.part holds4_7 0 337 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 1619 2172) (Block.part data4_6 0 1005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1619 2172 (by decide +kernel)) (Block.ok.part holds4_6 0 1005 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 2288 1503) (Block.part data4_5 0 1619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2288 1503 (by decide +kernel)) (Block.ok.part holds4_5 0 1619 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 3386 405) (Block.part data4_4 0 2288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3386 405 (by decide +kernel)) (Block.ok.part holds4_4 0 2288 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_3 640 2746)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 640 2746 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1487 2304) (Block.part data4_3 0 640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1487 2304 (by decide +kernel)) (Block.ok.part holds4_3 0 640 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2341 1450) (Block.part data4_2 0 1487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2341 1450 (by decide +kernel)) (Block.ok.part holds4_2 0 1487 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3157 634) (Block.part data4_1 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3157 634 (by decide +kernel)) (Block.ok.part holds4_1 0 2341 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3157)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3157 (by decide +kernel))

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.part data3_14 336 3680)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_14 336 3680 (by decide +kernel))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_13 887 3129) (Block.part data3_14 0 336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 887 3129 (by decide +kernel)) (Block.ok.part holds3_14 0 336 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_12 1338 2678) (Block.part data3_13 0 887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 1338 2678 (by decide +kernel)) (Block.ok.part holds3_13 0 887 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_11 1785 2231) (Block.part data3_12 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 1785 2231 (by decide +kernel)) (Block.ok.part holds3_12 0 1338 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_10 2353 1663) (Block.part data3_11 0 1785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2353 1663 (by decide +kernel)) (Block.ok.part holds3_11 0 1785 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_9 2888 1128) (Block.part data3_10 0 2353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2888 1128 (by decide +kernel)) (Block.ok.part holds3_10 0 2353 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_8 3400 616) (Block.part data3_9 0 2888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3400 616 (by decide +kernel)) (Block.ok.part holds3_9 0 2888 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_7 3754 262) (Block.part data3_8 0 3400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3754 262 (by decide +kernel)) (Block.ok.part holds3_8 0 3400 (by decide +kernel)))
