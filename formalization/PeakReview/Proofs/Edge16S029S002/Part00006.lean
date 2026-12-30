module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S029S002.Data

/-! Terminal root 16. The kernel checks every transition on 165,089 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029S002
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
  Block.pass (b := (Block.part data6_0 2333 502)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 2333 502 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_0 1605 728)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1605 728 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 795 810)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 795 810 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 795)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 795 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.part data5_3 2461 829)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 2461 829 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_3 1521 940)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 1521 940 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_3 610 911)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 610 911 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_2 2745 545) (Block.part data5_3 0 610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2745 545 (by decide +kernel)) (Block.ok.part holds5_3 0 610 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_2 1378 1367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1378 1367 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_1 3160 130) (Block.part data5_2 0 1378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3160 130 (by decide +kernel)) (Block.ok.part holds5_2 0 1378 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 1690 1470)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1690 1470 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 128 1562)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 128 1562 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 1715 1575) (Block.part data5_1 0 128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 1715 1575 (by decide +kernel)) (Block.ok.part holds5_1 0 128 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1715)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1715 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.part data4_9 1840 1964)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_9 1840 1964 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_8 3440 363) (Block.part data4_9 0 1840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3440 363 (by decide +kernel)) (Block.ok.part holds4_9 0 1840 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.part data4_8 1171 2269)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_8 1171 2269 (by decide +kernel))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_7 2677 1126) (Block.part data4_8 0 1171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2677 1126 (by decide +kernel)) (Block.ok.part holds4_8 0 1171 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.part data4_7 412 2265)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 412 2265 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_6 1995 1808) (Block.part data4_7 0 412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1995 1808 (by decide +kernel)) (Block.ok.part holds4_7 0 412 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_5 3563 240) (Block.part data4_6 0 1995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3563 240 (by decide +kernel)) (Block.ok.part holds4_6 0 1995 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_5 1270 2293)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 1270 2293 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 2632 1171) (Block.part data4_5 0 1270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2632 1171 (by decide +kernel)) (Block.ok.part holds4_5 0 1270 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 3705 98) (Block.part data4_4 0 2632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3705 98 (by decide +kernel)) (Block.ok.part holds4_4 0 2632 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_3 751 2954)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 751 2954 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1574 2229) (Block.part data4_3 0 751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1574 2229 (by decide +kernel)) (Block.ok.part holds4_3 0 751 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2339 1464) (Block.part data4_2 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2339 1464 (by decide +kernel)) (Block.ok.part holds4_2 0 1574 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3044 759) (Block.part data4_1 0 2339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3044 759 (by decide +kernel)) (Block.ok.part holds4_1 0 2339 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3044)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3044 (by decide +kernel))

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.part data3_14 837 3131)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_14 837 3131 (by decide +kernel))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_13 1405 2562) (Block.part data3_14 0 837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 1405 2562 (by decide +kernel)) (Block.ok.part holds3_14 0 837 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_12 1897 2070) (Block.part data3_13 0 1405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 1897 2070 (by decide +kernel)) (Block.ok.part holds3_13 0 1405 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_11 2310 1658) (Block.part data3_12 0 1897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 2310 1658 (by decide +kernel)) (Block.ok.part holds3_12 0 1897 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_10 2801 1166) (Block.part data3_11 0 2310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2801 1166 (by decide +kernel)) (Block.ok.part holds3_11 0 2310 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_9 3303 664) (Block.part data3_10 0 2801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3303 664 (by decide +kernel)) (Block.ok.part holds3_10 0 2801 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_8 3957 10) (Block.part data3_9 0 3303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3957 10 (by decide +kernel)) (Block.ok.part holds3_9 0 3303 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.part data3_8 693 3264)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_8 693 3264 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 1365 2603) (Block.part data3_8 0 693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1365 2603 (by decide +kernel)) (Block.ok.part holds3_8 0 693 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 2056 1911) (Block.part data3_7 0 1365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2056 1911 (by decide +kernel)) (Block.ok.part holds3_7 0 1365 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 2634 1333) (Block.part data3_6 0 2056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2634 1333 (by decide +kernel)) (Block.ok.part holds3_6 0 2056 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 3168 799) (Block.part data3_5 0 2634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3168 799 (by decide +kernel)) (Block.ok.part holds3_5 0 2634 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 3642 326) (Block.part data3_4 0 3168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3642 326 (by decide +kernel)) (Block.ok.part holds3_4 0 3168 (by decide +kernel)))
