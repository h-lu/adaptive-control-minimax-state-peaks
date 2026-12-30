module

public import PeakReview.Proofs.Edge16S101S013.Part00048

/-! Terminal root 16. The kernel checks every transition on 102,703 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_14 2433 1425) (Block.part data2_15 0 3220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 2433 1425 (by decide +kernel)) (Block.ok.part holds2_15 0 3220 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_13 1638 2221) (Block.part data2_14 0 2433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 1638 2221 (by decide +kernel)) (Block.ok.part holds2_14 0 2433 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_12 744 3114) (Block.part data2_13 0 1638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 744 3114 (by decide +kernel)) (Block.ok.part holds2_13 0 1638 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_11 39 3820) (Block.part data2_12 0 744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 39 3820 (by decide +kernel)) (Block.ok.part holds2_12 0 744 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_9 3216 642) (Block.add data2_10 (Block.part data2_11 0 39)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 3216 642 (by decide +kernel)) (Block.ok.add holds2_10 (Block.ok.part holds2_11 0 39 (by decide +kernel))))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_8 2442 1417) (Block.part data2_9 0 3216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 2442 1417 (by decide +kernel)) (Block.ok.part holds2_9 0 3216 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_7 1473 2385) (Block.part data2_8 0 2442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1473 2385 (by decide +kernel)) (Block.ok.part holds2_8 0 2442 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_6 454 3405) (Block.part data2_7 0 1473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 454 3405 (by decide +kernel)) (Block.ok.part holds2_7 0 1473 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 3384 474) (Block.add data2_5 (Block.part data2_6 0 454)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 3384 474 (by decide +kernel)) (Block.ok.add holds2_5 (Block.ok.part holds2_6 0 454 (by decide +kernel))))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 2353 1506) (Block.part data2_4 0 3384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2353 1506 (by decide +kernel)) (Block.ok.part holds2_4 0 3384 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 1455 2403) (Block.part data2_3 0 2353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 1455 2403 (by decide +kernel)) (Block.ok.part holds2_3 0 2353 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 734 3125) (Block.part data2_2 0 1455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 734 3125 (by decide +kernel)) (Block.ok.part holds2_2 0 1455 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 734 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.part data1_13 260 3671)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_13 260 3671 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_12 348 3582) (Block.part data1_13 0 260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 348 3582 (by decide +kernel)) (Block.ok.part holds1_13 0 260 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_11 190 3740) (Block.part data1_12 0 348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 190 3740 (by decide +kernel)) (Block.ok.part holds1_12 0 348 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 3811 120) (Block.add data1_10 (Block.part data1_11 0 190)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3811 120 (by decide +kernel)) (Block.ok.add holds1_10 (Block.ok.part holds1_11 0 190 (by decide +kernel))))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 3500 430) (Block.part data1_9 0 3811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 3500 430 (by decide +kernel)) (Block.ok.part holds1_9 0 3811 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 3334 596) (Block.part data1_8 0 3500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 3334 596 (by decide +kernel)) (Block.ok.part holds1_8 0 3500 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 3072 858) (Block.part data1_7 0 3334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 3072 858 (by decide +kernel)) (Block.ok.part holds1_7 0 3334 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 2445 1485) (Block.part data1_6 0 3072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2445 1485 (by decide +kernel)) (Block.ok.part holds1_6 0 3072 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 1656 2275) (Block.part data1_5 0 2445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1656 2275 (by decide +kernel)) (Block.ok.part holds1_5 0 2445 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 860 3070) (Block.part data1_4 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 860 3070 (by decide +kernel)) (Block.ok.part holds1_4 0 1656 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 438 3492) (Block.part data1_3 0 860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 438 3492 (by decide +kernel)) (Block.ok.part holds1_3 0 860 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 219 3711) (Block.part data1_2 0 438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 219 3711 (by decide +kernel)) (Block.ok.part holds1_2 0 438 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 219 (by decide +kernel)))
