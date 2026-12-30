module

public import PeakReview.Proofs.Edge16S101S012.Part00027

/-! Terminal root 16. The kernel checks every transition on 165,133 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 719 3258) (Block.part data5_9 0 1855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 719 3258 (by decide +kernel)) (Block.ok.part holds5_9 0 1855 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 3881 96) (Block.add data5_7 (Block.part data5_8 0 719)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3881 96 (by decide +kernel)) (Block.ok.add holds5_7 (Block.ok.part holds5_8 0 719 (by decide +kernel))))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 3178 799) (Block.part data5_6 0 3881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3178 799 (by decide +kernel)) (Block.ok.part holds5_6 0 3881 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 2598 1379) (Block.part data5_5 0 3178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2598 1379 (by decide +kernel)) (Block.ok.part holds5_5 0 3178 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 1899 2078) (Block.part data5_4 0 2598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1899 2078 (by decide +kernel)) (Block.ok.part holds5_4 0 2598 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1152 2825) (Block.part data5_3 0 1899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1152 2825 (by decide +kernel)) (Block.ok.part holds5_3 0 1899 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 566 3411) (Block.part data5_2 0 1152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 566 3411 (by decide +kernel)) (Block.ok.part holds5_2 0 1152 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 566 (by decide +kernel)))

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_21 3179 829) data4_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_21 3179 829 (by decide +kernel)) holds4_22)

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_20 2369 1639) (Block.part data4_21 0 3179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 2369 1639 (by decide +kernel)) (Block.ok.part holds4_21 0 3179 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_19 1512 2496) (Block.part data4_20 0 2369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 1512 2496 (by decide +kernel)) (Block.ok.part holds4_20 0 2369 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_18 606 3401) (Block.part data4_19 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 606 3401 (by decide +kernel)) (Block.ok.part holds4_19 0 1512 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 3803 205) (Block.add data4_17 (Block.part data4_18 0 606)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 3803 205 (by decide +kernel)) (Block.ok.add holds4_17 (Block.ok.part holds4_18 0 606 (by decide +kernel))))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 2963 1045) (Block.part data4_16 0 3803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 2963 1045 (by decide +kernel)) (Block.ok.part holds4_16 0 3803 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 2100 1908) (Block.part data4_15 0 2963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 2100 1908 (by decide +kernel)) (Block.ok.part holds4_15 0 2963 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 1398 2609) (Block.part data4_14 0 2100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 1398 2609 (by decide +kernel)) (Block.ok.part holds4_14 0 2100 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_12 572 3436) (Block.part data4_13 0 1398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 572 3436 (by decide +kernel)) (Block.ok.part holds4_13 0 1398 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 3782 226) (Block.add data4_11 (Block.part data4_12 0 572)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 3782 226 (by decide +kernel)) (Block.ok.add holds4_11 (Block.ok.part holds4_12 0 572 (by decide +kernel))))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 3018 989) (Block.part data4_10 0 3782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3018 989 (by decide +kernel)) (Block.ok.part holds4_10 0 3782 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 2074 1934) (Block.part data4_9 0 3018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2074 1934 (by decide +kernel)) (Block.ok.part holds4_9 0 3018 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 1191 2817) (Block.part data4_8 0 2074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1191 2817 (by decide +kernel)) (Block.ok.part holds4_8 0 2074 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 303 3705) (Block.part data4_7 0 1191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 303 3705 (by decide +kernel)) (Block.ok.part holds4_7 0 1191 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 3411 596) (Block.add data4_5 (Block.part data4_6 0 303)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3411 596 (by decide +kernel)) (Block.ok.add holds4_5 (Block.ok.part holds4_6 0 303 (by decide +kernel))))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2388 1620) (Block.part data4_4 0 3411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2388 1620 (by decide +kernel)) (Block.ok.part holds4_4 0 3411 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1514 2494) (Block.part data4_3 0 2388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1514 2494 (by decide +kernel)) (Block.ok.part holds4_3 0 2388 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 714 3294) (Block.part data4_2 0 1514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 714 3294 (by decide +kernel)) (Block.ok.part holds4_2 0 1514 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 714 (by decide +kernel)))

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.add (Block.part data3_17 3556 447) data3_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_17 3556 447 (by decide +kernel)) holds3_18)

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_16 2933 1070) (Block.part data3_17 0 3556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 2933 1070 (by decide +kernel)) (Block.ok.part holds3_17 0 3556 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_15 2450 1553) (Block.part data3_16 0 2933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 2450 1553 (by decide +kernel)) (Block.ok.part holds3_16 0 2933 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_14 2003 2000) (Block.part data3_15 0 2450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 2003 2000 (by decide +kernel)) (Block.ok.part holds3_15 0 2450 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 1536 2467) (Block.part data3_14 0 2003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 1536 2467 (by decide +kernel)) (Block.ok.part holds3_14 0 2003 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 996 3007) (Block.part data3_13 0 1536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 996 3007 (by decide +kernel)) (Block.ok.part holds3_13 0 1536 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 570 3433) (Block.part data3_12 0 996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 570 3433 (by decide +kernel)) (Block.ok.part holds3_12 0 996 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_9 3998 6) (Block.add data3_10 (Block.part data3_11 0 570)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3998 6 (by decide +kernel)) (Block.ok.add holds3_10 (Block.ok.part holds3_11 0 570 (by decide +kernel))))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 3512 491) (Block.part data3_9 0 3998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3512 491 (by decide +kernel)) (Block.ok.part holds3_9 0 3998 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 3088 915) (Block.part data3_8 0 3512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3088 915 (by decide +kernel)) (Block.ok.part holds3_8 0 3512 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 2676 1327) (Block.part data3_7 0 3088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2676 1327 (by decide +kernel)) (Block.ok.part holds3_7 0 3088 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 2220 1783) (Block.part data3_6 0 2676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2220 1783 (by decide +kernel)) (Block.ok.part holds3_6 0 2676 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1776 2227) (Block.part data3_5 0 2220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1776 2227 (by decide +kernel)) (Block.ok.part holds3_5 0 2220 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1308 2695) (Block.part data3_4 0 1776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1308 2695 (by decide +kernel)) (Block.ok.part holds3_4 0 1776 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 882 3121) (Block.part data3_3 0 1308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 882 3121 (by decide +kernel)) (Block.ok.part holds3_3 0 1308 (by decide +kernel)))
