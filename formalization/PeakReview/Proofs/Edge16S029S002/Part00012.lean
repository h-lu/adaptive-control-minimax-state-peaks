module

public import PeakReview.Proofs.Edge16S029S002.Part00006

/-! Terminal root 16. The kernel checks every transition on 131,305 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 3923 44) (Block.part data3_3 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3923 44 (by decide +kernel)) (Block.ok.part holds3_3 0 3642 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_2 211 3712)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 211 3712 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 236 3731) (Block.part data3_2 0 211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 236 3731 (by decide +kernel)) (Block.ok.part holds3_2 0 211 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 236 (by decide +kernel)))

theorem holds1_15 : Block.ok 16 data1_15 :=
  Block.pass (b := (Block.add (Block.part data2_15 3616 322) data2_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_15 3616 322 (by decide +kernel)) holds2_16)

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_14 3510 428) (Block.part data2_15 0 3616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 3510 428 (by decide +kernel)) (Block.ok.part holds2_15 0 3616 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_13 3168 770) (Block.part data2_14 0 3510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3168 770 (by decide +kernel)) (Block.ok.part holds2_14 0 3510 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_12 2790 1148) (Block.part data2_13 0 3168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 2790 1148 (by decide +kernel)) (Block.ok.part holds2_13 0 3168 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_11 2552 1387) (Block.part data2_12 0 2790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 2552 1387 (by decide +kernel)) (Block.ok.part holds2_12 0 2790 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 2035 1903) (Block.part data2_11 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 2035 1903 (by decide +kernel)) (Block.ok.part holds2_11 0 2552 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 1688 2250) (Block.part data2_10 0 2035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 1688 2250 (by decide +kernel)) (Block.ok.part holds2_10 0 2035 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 1308 2630) (Block.part data2_9 0 1688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1308 2630 (by decide +kernel)) (Block.ok.part holds2_9 0 1688 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 1071 2867) (Block.part data2_8 0 1308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1071 2867 (by decide +kernel)) (Block.ok.part holds2_8 0 1308 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 1263 2675) (Block.part data2_7 0 1071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1263 2675 (by decide +kernel)) (Block.ok.part holds2_7 0 1071 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 1193 2746) (Block.part data2_6 0 1263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1193 2746 (by decide +kernel)) (Block.ok.part holds2_6 0 1263 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1359 2579) (Block.part data2_5 0 1193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1359 2579 (by decide +kernel)) (Block.ok.part holds2_5 0 1193 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1231 2707) (Block.part data2_4 0 1359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1231 2707 (by decide +kernel)) (Block.ok.part holds2_4 0 1359 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 932 3006) (Block.part data2_3 0 1231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 932 3006 (by decide +kernel)) (Block.ok.part holds2_3 0 1231 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 543 3395) (Block.part data2_2 0 932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 543 3395 (by decide +kernel)) (Block.ok.part holds2_2 0 932 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 543 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_14 3182 830) data1_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_14 3182 830 (by decide +kernel)) holds1_15)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_13 2439 1572) (Block.part data1_14 0 3182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_13 2439 1572 (by decide +kernel)) (Block.ok.part holds1_14 0 3182 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_12 1437 2575) (Block.part data1_13 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 1437 2575 (by decide +kernel)) (Block.ok.part holds1_13 0 2439 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_11 563 3449) (Block.part data1_12 0 1437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 563 3449 (by decide +kernel)) (Block.ok.part holds1_12 0 1437 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 3497 515) (Block.add data1_10 (Block.part data1_11 0 563)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3497 515 (by decide +kernel)) (Block.ok.add holds1_10 (Block.ok.part holds1_11 0 563 (by decide +kernel))))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 2591 1420) (Block.part data1_9 0 3497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2591 1420 (by decide +kernel)) (Block.ok.part holds1_9 0 3497 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_7 1644 2368) (Block.part data1_8 0 2591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1644 2368 (by decide +kernel)) (Block.ok.part holds1_8 0 2591 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_6 744 3268) (Block.part data1_7 0 1644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 744 3268 (by decide +kernel)) (Block.ok.part holds1_7 0 1644 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 3770 242) (Block.add data1_5 (Block.part data1_6 0 744)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3770 242 (by decide +kernel)) (Block.ok.add holds1_5 (Block.ok.part holds1_6 0 744 (by decide +kernel))))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 2846 1166) (Block.part data1_4 0 3770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2846 1166 (by decide +kernel)) (Block.ok.part holds1_4 0 3770 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 1876 2135) (Block.part data1_3 0 2846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1876 2135 (by decide +kernel)) (Block.ok.part holds1_3 0 2846 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 930 3082) (Block.part data1_2 0 1876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 930 3082 (by decide +kernel)) (Block.ok.part holds1_2 0 1876 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 930 (by decide +kernel)))
