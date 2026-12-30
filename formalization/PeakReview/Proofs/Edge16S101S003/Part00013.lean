module

public import PeakReview.Proofs.Edge16S101S003.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,281 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_13 3109 898) (Block.part data8_14 0 2109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 3109 898 (by decide +kernel)) (Block.ok.part holds8_14 0 2109 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_13 171 2938)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_13 171 2938 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_12 1248 2760) (Block.part data8_13 0 171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1248 2760 (by decide +kernel)) (Block.ok.part holds8_13 0 171 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_11 2246 1762) (Block.part data8_12 0 1248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2246 1762 (by decide +kernel)) (Block.ok.part holds8_12 0 1248 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_10 3232 775) (Block.part data8_11 0 2246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 3232 775 (by decide +kernel)) (Block.ok.part holds8_11 0 2246 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.part data8_10 195 3037)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_10 195 3037 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_9 1046 2962) (Block.part data8_10 0 195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1046 2962 (by decide +kernel)) (Block.ok.part holds8_10 0 195 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_8 1894 2114) (Block.part data8_9 0 1046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1894 2114 (by decide +kernel)) (Block.ok.part holds8_9 0 1046 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_7 2806 1202) (Block.part data8_8 0 1894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2806 1202 (by decide +kernel)) (Block.ok.part holds8_8 0 1894 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_6 3707 300) (Block.part data8_7 0 2806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3707 300 (by decide +kernel)) (Block.ok.part holds8_7 0 2806 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_6 316 3391)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 316 3391 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 862 3146) (Block.part data8_6 0 316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 862 3146 (by decide +kernel)) (Block.ok.part holds8_6 0 316 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 1431 2577) (Block.part data8_5 0 862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1431 2577 (by decide +kernel)) (Block.ok.part holds8_5 0 862 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 1916 2091) (Block.part data8_4 0 1431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 1916 2091 (by decide +kernel)) (Block.ok.part holds8_4 0 1431 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2522 1486) (Block.part data8_3 0 1916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2522 1486 (by decide +kernel)) (Block.ok.part holds8_3 0 1916 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 3168 840) (Block.part data8_2 0 2522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3168 840 (by decide +kernel)) (Block.ok.part holds8_2 0 2522 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3453 554) (Block.part data8_1 0 3168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3453 554 (by decide +kernel)) (Block.ok.part holds8_1 0 3168 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3453)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3453 (by decide +kernel))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.part data7_20 193 3775)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_20 193 3775 (by decide +kernel))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_19 419 3549) (Block.part data7_20 0 193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 419 3549 (by decide +kernel)) (Block.ok.part holds7_20 0 193 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_18 879 3088) (Block.part data7_19 0 419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 879 3088 (by decide +kernel)) (Block.ok.part holds7_19 0 419 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_17 1293 2675) (Block.part data7_18 0 879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 1293 2675 (by decide +kernel)) (Block.ok.part holds7_18 0 879 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_16 1685 2282) (Block.part data7_17 0 1293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1685 2282 (by decide +kernel)) (Block.ok.part holds7_17 0 1293 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_15 2089 1879) (Block.part data7_16 0 1685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2089 1879 (by decide +kernel)) (Block.ok.part holds7_16 0 1685 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_14 2546 1421) (Block.part data7_15 0 2089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2546 1421 (by decide +kernel)) (Block.ok.part holds7_15 0 2089 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_13 2802 1166) (Block.part data7_14 0 2546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2802 1166 (by decide +kernel)) (Block.ok.part holds7_14 0 2546 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_12 3120 848) (Block.part data7_13 0 2802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 3120 848 (by decide +kernel)) (Block.ok.part holds7_13 0 2802 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_11 3599 368) (Block.part data7_12 0 3120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 3599 368 (by decide +kernel)) (Block.ok.part holds7_12 0 3120 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.part data7_11 64 3535)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_11 64 3535 (by decide +kernel))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_10 453 3515) (Block.part data7_11 0 64))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 453 3515 (by decide +kernel)) (Block.ok.part holds7_11 0 64 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_9 714 3253) (Block.part data7_10 0 453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 714 3253 (by decide +kernel)) (Block.ok.part holds7_10 0 453 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_8 934 3034) (Block.part data7_9 0 714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 934 3034 (by decide +kernel)) (Block.ok.part holds7_9 0 714 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_7 1258 2709) (Block.part data7_8 0 934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1258 2709 (by decide +kernel)) (Block.ok.part holds7_8 0 934 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_6 1586 2382) (Block.part data7_7 0 1258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 1586 2382 (by decide +kernel)) (Block.ok.part holds7_7 0 1258 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 2006 1962) (Block.part data7_6 0 1586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2006 1962 (by decide +kernel)) (Block.ok.part holds7_6 0 1586 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 2293 1674) (Block.part data7_5 0 2006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2293 1674 (by decide +kernel)) (Block.ok.part holds7_5 0 2006 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 2616 1352) (Block.part data7_4 0 2293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2616 1352 (by decide +kernel)) (Block.ok.part holds7_4 0 2293 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 2979 988) (Block.part data7_3 0 2616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2979 988 (by decide +kernel)) (Block.ok.part holds7_3 0 2616 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 3414 554) (Block.part data7_2 0 2979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3414 554 (by decide +kernel)) (Block.ok.part holds7_2 0 2979 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3797 170) (Block.part data7_1 0 3414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3797 170 (by decide +kernel)) (Block.ok.part holds7_1 0 3414 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3797)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3797 (by decide +kernel))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_21 2855 1053) data6_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 2855 1053 (by decide +kernel)) holds6_22)
