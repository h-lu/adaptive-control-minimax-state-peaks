module

public import PeakReview.Proofs.Edge16S104S007.Part00027

/-! Terminal root 16. The kernel checks every transition on 96,925 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 1754 2055) (Block.part data2_13 0 2524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 1754 2055 (by decide +kernel)) (Block.ok.part holds2_13 0 2524 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 1147 2662) (Block.part data2_12 0 1754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 1147 2662 (by decide +kernel)) (Block.ok.part holds2_12 0 1754 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 639 3171) (Block.part data2_11 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 639 3171 (by decide +kernel)) (Block.ok.part holds2_11 0 1147 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_9 157 3652) (Block.part data2_10 0 639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 157 3652 (by decide +kernel)) (Block.ok.part holds2_10 0 639 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 3456 353) (Block.add data2_8 (Block.part data2_9 0 157)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3456 353 (by decide +kernel)) (Block.ok.add holds2_8 (Block.ok.part holds2_9 0 157 (by decide +kernel))))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 2895 914) (Block.part data2_7 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2895 914 (by decide +kernel)) (Block.ok.part holds2_7 0 3456 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 2433 1377) (Block.part data2_6 0 2895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2433 1377 (by decide +kernel)) (Block.ok.part holds2_6 0 2895 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1730 2079) (Block.part data2_5 0 2433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1730 2079 (by decide +kernel)) (Block.ok.part holds2_5 0 2433 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1179 2630) (Block.part data2_4 0 1730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1179 2630 (by decide +kernel)) (Block.ok.part holds2_4 0 1730 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 700 3109) (Block.part data2_3 0 1179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 700 3109 (by decide +kernel)) (Block.ok.part holds2_3 0 1179 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 343 3466) (Block.part data2_2 0 700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 343 3466 (by decide +kernel)) (Block.ok.part holds2_2 0 700 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 343 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_12 3781 243) data1_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 3781 243 (by decide +kernel)) holds1_13)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 3522 502) (Block.part data1_12 0 3781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3522 502 (by decide +kernel)) (Block.ok.part holds1_12 0 3781 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 3070 954) (Block.part data1_11 0 3522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3070 954 (by decide +kernel)) (Block.ok.part holds1_11 0 3522 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 2693 1331) (Block.part data1_10 0 3070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2693 1331 (by decide +kernel)) (Block.ok.part holds1_10 0 3070 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 2438 1586) (Block.part data1_9 0 2693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2438 1586 (by decide +kernel)) (Block.ok.part holds1_9 0 2693 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 2080 1944) (Block.part data1_8 0 2438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 2080 1944 (by decide +kernel)) (Block.ok.part holds1_8 0 2438 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 1829 2196) (Block.part data1_7 0 2080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1829 2196 (by decide +kernel)) (Block.ok.part holds1_7 0 2080 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 1418 2606) (Block.part data1_6 0 1829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1418 2606 (by decide +kernel)) (Block.ok.part holds1_6 0 1829 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 1200 2824) (Block.part data1_5 0 1418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1200 2824 (by decide +kernel)) (Block.ok.part holds1_5 0 1418 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 869 3155) (Block.part data1_4 0 1200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 869 3155 (by decide +kernel)) (Block.ok.part holds1_4 0 1200 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 549 3475) (Block.part data1_3 0 869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 549 3475 (by decide +kernel)) (Block.ok.part holds1_3 0 869 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 357 3667) (Block.part data1_2 0 549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 357 3667 (by decide +kernel)) (Block.ok.part holds1_2 0 549 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 357 (by decide +kernel)))
