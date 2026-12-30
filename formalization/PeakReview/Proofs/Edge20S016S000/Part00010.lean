module

public import PeakReview.Proofs.Edge20S016S000.Part00006

/-! Terminal root 20. The kernel checks every transition on 90,850 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3453 432) (Block.part data3_1 0 3392))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3453 432 (by decide +kernel)) (Block.ok.part holds3_1 0 3392 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3453)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3453 (by decide +kernel))

theorem holds1_9 : Block.ok 20 data1_9 :=
  Block.pass (b := (Block.part data2_8 226 3746)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_8 226 3746 (by decide +kernel))

theorem holds1_8 : Block.ok 20 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 516 3456) (Block.part data2_8 0 226))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 516 3456 (by decide +kernel)) (Block.ok.part holds2_8 0 226 (by decide +kernel)))

theorem holds1_7 : Block.ok 20 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 666 3306) (Block.part data2_7 0 516))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 666 3306 (by decide +kernel)) (Block.ok.part holds2_7 0 516 (by decide +kernel)))

theorem holds1_6 : Block.ok 20 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1013 2959) (Block.part data2_6 0 666))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1013 2959 (by decide +kernel)) (Block.ok.part holds2_6 0 666 (by decide +kernel)))

theorem holds1_5 : Block.ok 20 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1393 2579) (Block.part data2_5 0 1013))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1393 2579 (by decide +kernel)) (Block.ok.part holds2_5 0 1013 (by decide +kernel)))

theorem holds1_4 : Block.ok 20 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1677 2295) (Block.part data2_4 0 1393))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1677 2295 (by decide +kernel)) (Block.ok.part holds2_4 0 1393 (by decide +kernel)))

theorem holds1_3 : Block.ok 20 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 1805 2167) (Block.part data2_3 0 1677))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1805 2167 (by decide +kernel)) (Block.ok.part holds2_3 0 1677 (by decide +kernel)))

theorem holds1_2 : Block.ok 20 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2186 1786) (Block.part data2_2 0 1805))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2186 1786 (by decide +kernel)) (Block.ok.part holds2_2 0 1805 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2884 1087) (Block.part data2_1 0 2186))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2884 1087 (by decide +kernel)) (Block.ok.part holds2_1 0 2186 (by decide +kernel)))

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2884)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2884 (by decide +kernel))

theorem holds0_10 : Block.ok 20 data0_10 :=
  Block.pass (b := (Block.part data1_9 197 3783)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_9 197 3783 (by decide +kernel))

theorem holds0_9 : Block.ok 20 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 428 3552) (Block.part data1_9 0 197))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 428 3552 (by decide +kernel)) (Block.ok.part holds1_9 0 197 (by decide +kernel)))

theorem holds0_8 : Block.ok 20 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 751 3229) (Block.part data1_8 0 428))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 751 3229 (by decide +kernel)) (Block.ok.part holds1_8 0 428 (by decide +kernel)))

theorem holds0_7 : Block.ok 20 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 883 3097) (Block.part data1_7 0 751))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 883 3097 (by decide +kernel)) (Block.ok.part holds1_7 0 751 (by decide +kernel)))

theorem holds0_6 : Block.ok 20 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 1113 2867) (Block.part data1_6 0 883))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1113 2867 (by decide +kernel)) (Block.ok.part holds1_6 0 883 (by decide +kernel)))

theorem holds0_5 : Block.ok 20 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 1483 2497) (Block.part data1_5 0 1113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1483 2497 (by decide +kernel)) (Block.ok.part holds1_5 0 1113 (by decide +kernel)))

theorem holds0_4 : Block.ok 20 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 1681 2299) (Block.part data1_4 0 1483))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1681 2299 (by decide +kernel)) (Block.ok.part holds1_4 0 1483 (by decide +kernel)))

theorem holds0_3 : Block.ok 20 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 2035 1945) (Block.part data1_3 0 1681))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2035 1945 (by decide +kernel)) (Block.ok.part holds1_3 0 1681 (by decide +kernel)))

theorem holds0_2 : Block.ok 20 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2435 1545) (Block.part data1_2 0 2035))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2435 1545 (by decide +kernel)) (Block.ok.part holds1_2 0 2035 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2989 990) (Block.part data1_1 0 2435))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2989 990 (by decide +kernel)) (Block.ok.part holds1_1 0 2435 (by decide +kernel)))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2989)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2989 (by decide +kernel))
