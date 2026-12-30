module

public import PeakReview.Proofs.Edge16S078.Part00076

/-! Terminal root 16. The kernel checks every transition on 165,834 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 3068 922) (Block.add data15_9 (Block.part data15_10 0 939)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3068 922 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 939 (by decide +kernel))))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_7 1207 2783) (Block.part data15_8 0 3068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 1207 2783 (by decide +kernel)) (Block.ok.part holds15_8 0 3068 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 3332 659) (Block.add data15_6 (Block.part data15_7 0 1207)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 3332 659 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 1207 (by decide +kernel))))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 1451 2539) (Block.part data15_5 0 3332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1451 2539 (by decide +kernel)) (Block.ok.part holds15_5 0 3332 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3592 398) (Block.add data15_3 (Block.part data15_4 0 1451)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3592 398 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 1451 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1775 2215) (Block.part data15_2 0 3592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1775 2215 (by decide +kernel)) (Block.ok.part holds15_2 0 3592 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1775 (by decide +kernel)))

theorem holds13_17 : Block.ok 16 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_23 2716 1234) data14_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 2716 1234 (by decide +kernel)) holds14_24)

theorem holds13_16 : Block.ok 16 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_22 1525 2425) (Block.part data14_23 0 2716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 1525 2425 (by decide +kernel)) (Block.ok.part holds14_23 0 2716 (by decide +kernel)))

theorem holds13_15 : Block.ok 16 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_21 168 3782) (Block.part data14_22 0 1525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 168 3782 (by decide +kernel)) (Block.ok.part holds14_22 0 1525 (by decide +kernel)))

theorem holds13_14 : Block.ok 16 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_19 2797 1153) (Block.add data14_20 (Block.part data14_21 0 168)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 2797 1153 (by decide +kernel)) (Block.ok.add holds14_20 (Block.ok.part holds14_21 0 168 (by decide +kernel))))

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_18 1436 2513) (Block.part data14_19 0 2797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 1436 2513 (by decide +kernel)) (Block.ok.part holds14_19 0 2797 (by decide +kernel)))

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_16 3747 203) (Block.add data14_17 (Block.part data14_18 0 1436)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 3747 203 (by decide +kernel)) (Block.ok.add holds14_17 (Block.ok.part holds14_18 0 1436 (by decide +kernel))))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_15 2102 1848) (Block.part data14_16 0 3747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 2102 1848 (by decide +kernel)) (Block.ok.part holds14_16 0 3747 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_14 372 3578) (Block.part data14_15 0 2102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 372 3578 (by decide +kernel)) (Block.ok.part holds14_15 0 2102 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 2636 1313) (Block.add data14_13 (Block.part data14_14 0 372)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 2636 1313 (by decide +kernel)) (Block.ok.add holds14_13 (Block.ok.part holds14_14 0 372 (by decide +kernel))))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_11 1030 2920) (Block.part data14_12 0 2636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 1030 2920 (by decide +kernel)) (Block.ok.part holds14_12 0 2636 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 3313 637) (Block.add data14_10 (Block.part data14_11 0 1030)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 3313 637 (by decide +kernel)) (Block.ok.add holds14_10 (Block.ok.part holds14_11 0 1030 (by decide +kernel))))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 1604 2346) (Block.part data14_9 0 3313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1604 2346 (by decide +kernel)) (Block.ok.part holds14_9 0 3313 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 3821 128) (Block.add data14_7 (Block.part data14_8 0 1604)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 3821 128 (by decide +kernel)) (Block.ok.add holds14_7 (Block.ok.part holds14_8 0 1604 (by decide +kernel))))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 2070 1880) (Block.part data14_6 0 3821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 2070 1880 (by decide +kernel)) (Block.ok.part holds14_6 0 3821 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 459 3491) (Block.part data14_5 0 2070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 459 3491 (by decide +kernel)) (Block.ok.part holds14_5 0 2070 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2831 1119) (Block.add data14_3 (Block.part data14_4 0 459)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2831 1119 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 459 (by decide +kernel))))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1417 2533) (Block.part data14_2 0 2831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1417 2533 (by decide +kernel)) (Block.ok.part holds14_2 0 2831 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1417 (by decide +kernel)))

theorem holds12_14 : Block.ok 16 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_16 3082 918) data13_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 3082 918 (by decide +kernel)) holds13_17)

theorem holds12_13 : Block.ok 16 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_15 2326 1673) (Block.part data13_16 0 3082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 2326 1673 (by decide +kernel)) (Block.ok.part holds13_16 0 3082 (by decide +kernel)))

theorem holds12_12 : Block.ok 16 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_14 1539 2461) (Block.part data13_15 0 2326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 1539 2461 (by decide +kernel)) (Block.ok.part holds13_15 0 2326 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_13 791 3208) (Block.part data13_14 0 1539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 791 3208 (by decide +kernel)) (Block.ok.part holds13_14 0 1539 (by decide +kernel)))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_11 3992 7) (Block.add data13_12 (Block.part data13_13 0 791)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 3992 7 (by decide +kernel)) (Block.ok.add holds13_12 (Block.ok.part holds13_13 0 791 (by decide +kernel))))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 3143 857) (Block.part data13_11 0 3992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 3143 857 (by decide +kernel)) (Block.ok.part holds13_11 0 3992 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 2278 1721) (Block.part data13_10 0 3143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 2278 1721 (by decide +kernel)) (Block.ok.part holds13_10 0 3143 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 1481 2519) (Block.part data13_9 0 2278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 1481 2519 (by decide +kernel)) (Block.ok.part holds13_9 0 2278 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 740 3260) (Block.part data13_8 0 1481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 740 3260 (by decide +kernel)) (Block.ok.part holds13_8 0 1481 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 3840 160) (Block.add data13_6 (Block.part data13_7 0 740)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3840 160 (by decide +kernel)) (Block.ok.add holds13_6 (Block.ok.part holds13_7 0 740 (by decide +kernel))))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2981 1018) (Block.part data13_5 0 3840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2981 1018 (by decide +kernel)) (Block.ok.part holds13_5 0 3840 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2076 1924) (Block.part data13_4 0 2981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2076 1924 (by decide +kernel)) (Block.ok.part holds13_4 0 2981 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1367 2632) (Block.part data13_3 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1367 2632 (by decide +kernel)) (Block.ok.part holds13_3 0 2076 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 637 3363) (Block.part data13_2 0 1367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 637 3363 (by decide +kernel)) (Block.ok.part holds13_2 0 1367 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 637 (by decide +kernel)))

theorem holds11_13 : Block.ok 16 data11_13 :=
  Block.pass (b := (Block.part data12_14 311 3599)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_14 311 3599 (by decide +kernel))

theorem holds11_12 : Block.ok 16 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_13 439 3471) (Block.part data12_14 0 311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 439 3471 (by decide +kernel)) (Block.ok.part holds12_14 0 311 (by decide +kernel)))
