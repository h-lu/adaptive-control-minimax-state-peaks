module

public import PeakReview.Proofs.Edge16S110S005.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,489 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.part data8_8 152 3257)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 152 3257 (by decide +kernel))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_7 848 3086) (Block.part data8_8 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 848 3086 (by decide +kernel)) (Block.ok.part holds8_8 0 152 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_6 1524 2409) (Block.part data8_7 0 848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1524 2409 (by decide +kernel)) (Block.ok.part holds8_7 0 848 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_5 2350 1584) (Block.part data8_6 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2350 1584 (by decide +kernel)) (Block.ok.part holds8_6 0 1524 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 3231 702) (Block.part data8_5 0 2350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 3231 702 (by decide +kernel)) (Block.ok.part holds8_5 0 2350 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_4 196 3035)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 196 3035 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 1242 2691) (Block.part data8_4 0 196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 1242 2691 (by decide +kernel)) (Block.ok.part holds8_4 0 196 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2056 1878) (Block.part data8_3 0 1242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2056 1878 (by decide +kernel)) (Block.ok.part holds8_3 0 1242 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2758 1175) (Block.part data8_2 0 2056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2758 1175 (by decide +kernel)) (Block.ok.part holds8_2 0 2056 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3272 661) (Block.part data8_1 0 2758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3272 661 (by decide +kernel)) (Block.ok.part holds8_1 0 2758 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3272)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3272 (by decide +kernel))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.part data7_19 605 3407)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_19 605 3407 (by decide +kernel))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_18 1255 2757) (Block.part data7_19 0 605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 1255 2757 (by decide +kernel)) (Block.ok.part holds7_19 0 605 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_17 2003 2009) (Block.part data7_18 0 1255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 2003 2009 (by decide +kernel)) (Block.ok.part holds7_18 0 1255 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_16 2995 1016) (Block.part data7_17 0 2003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 2995 1016 (by decide +kernel)) (Block.ok.part holds7_17 0 2003 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_15 3867 145) (Block.part data7_16 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 3867 145 (by decide +kernel)) (Block.ok.part holds7_16 0 2995 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.part data7_15 523 3344)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_15 523 3344 (by decide +kernel))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_14 1201 2811) (Block.part data7_15 0 523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 1201 2811 (by decide +kernel)) (Block.ok.part holds7_15 0 523 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_13 1876 2136) (Block.part data7_14 0 1201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1876 2136 (by decide +kernel)) (Block.ok.part holds7_14 0 1201 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_12 2582 1429) (Block.part data7_13 0 1876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 2582 1429 (by decide +kernel)) (Block.ok.part holds7_13 0 1876 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_11 3207 805) (Block.part data7_12 0 2582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 3207 805 (by decide +kernel)) (Block.ok.part holds7_12 0 2582 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_10 3820 192) (Block.part data7_11 0 3207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 3820 192 (by decide +kernel)) (Block.ok.part holds7_11 0 3207 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.part data7_10 365 3455)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_10 365 3455 (by decide +kernel))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_9 954 3058) (Block.part data7_10 0 365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 954 3058 (by decide +kernel)) (Block.ok.part holds7_10 0 365 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_8 1409 2602) (Block.part data7_9 0 954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 1409 2602 (by decide +kernel)) (Block.ok.part holds7_9 0 954 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 1947 2065) (Block.part data7_8 0 1409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1947 2065 (by decide +kernel)) (Block.ok.part holds7_8 0 1409 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 2549 1463) (Block.part data7_7 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2549 1463 (by decide +kernel)) (Block.ok.part holds7_7 0 1947 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 3146 866) (Block.part data7_6 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3146 866 (by decide +kernel)) (Block.ok.part holds7_6 0 2549 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_4 3826 185) (Block.part data7_5 0 3146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3826 185 (by decide +kernel)) (Block.ok.part holds7_5 0 3146 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_4 535 3291)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 535 3291 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 1236 2776) (Block.part data7_4 0 535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1236 2776 (by decide +kernel)) (Block.ok.part holds7_4 0 535 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1949 2063) (Block.part data7_3 0 1236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1949 2063 (by decide +kernel)) (Block.ok.part holds7_3 0 1236 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2773 1239) (Block.part data7_2 0 1949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2773 1239 (by decide +kernel)) (Block.ok.part holds7_2 0 1949 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3402 609) (Block.part data7_1 0 2773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3402 609 (by decide +kernel)) (Block.ok.part holds7_1 0 2773 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3402)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3402 (by decide +kernel))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_22 3520 406) data6_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3520 406 (by decide +kernel)) holds6_23)

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_21 3195 731) (Block.part data6_22 0 3520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 3195 731 (by decide +kernel)) (Block.ok.part holds6_22 0 3520 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_20 3003 923) (Block.part data6_21 0 3195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 3003 923 (by decide +kernel)) (Block.ok.part holds6_21 0 3195 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_19 2747 1179) (Block.part data6_20 0 3003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 2747 1179 (by decide +kernel)) (Block.ok.part holds6_20 0 3003 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_18 2306 1620) (Block.part data6_19 0 2747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2306 1620 (by decide +kernel)) (Block.ok.part holds6_19 0 2747 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_17 2041 1885) (Block.part data6_18 0 2306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 2041 1885 (by decide +kernel)) (Block.ok.part holds6_18 0 2306 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_16 1926 2000) (Block.part data6_17 0 2041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1926 2000 (by decide +kernel)) (Block.ok.part holds6_17 0 2041 (by decide +kernel)))
