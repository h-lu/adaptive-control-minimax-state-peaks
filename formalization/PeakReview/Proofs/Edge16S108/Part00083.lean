module

public import PeakReview.Proofs.Edge16S108.Part00076

/-! Terminal root 16. The kernel checks every transition on 160,528 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S108
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_15 3569 423) data15_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 3569 423 (by decide +kernel)) holds15_16)

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 3188 804) (Block.part data15_15 0 3569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 3188 804 (by decide +kernel)) (Block.ok.part holds15_15 0 3569 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 2712 1280) (Block.part data15_14 0 3188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 2712 1280 (by decide +kernel)) (Block.ok.part holds15_14 0 3188 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_12 2087 1904) (Block.part data15_13 0 2712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 2087 1904 (by decide +kernel)) (Block.ok.part holds15_13 0 2712 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_11 1348 2644) (Block.part data15_12 0 2087))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 1348 2644 (by decide +kernel)) (Block.ok.part holds15_12 0 2087 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 453 3539) (Block.part data15_11 0 1348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 453 3539 (by decide +kernel)) (Block.ok.part holds15_11 0 1348 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 3484 507) (Block.add data15_9 (Block.part data15_10 0 453)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3484 507 (by decide +kernel)) (Block.ok.add holds15_9 (Block.ok.part holds15_10 0 453 (by decide +kernel))))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 2488 1504) (Block.part data15_8 0 3484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 2488 1504 (by decide +kernel)) (Block.ok.part holds15_8 0 3484 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 1487 2505) (Block.part data15_7 0 2488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 1487 2505 (by decide +kernel)) (Block.ok.part holds15_7 0 2488 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 336 3656) (Block.part data15_6 0 1487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 336 3656 (by decide +kernel)) (Block.ok.part holds15_6 0 1487 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3237 755) (Block.add data15_4 (Block.part data15_5 0 336)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3237 755 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 336 (by decide +kernel))))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2202 1790) (Block.part data15_3 0 3237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2202 1790 (by decide +kernel)) (Block.ok.part holds15_3 0 3237 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1179 2813) (Block.part data15_2 0 2202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1179 2813 (by decide +kernel)) (Block.ok.part holds15_2 0 2202 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1179 (by decide +kernel)))

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.part data14_13 151 3661)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_13 151 3661 (by decide +kernel))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_12 284 3527) (Block.part data14_13 0 151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 284 3527 (by decide +kernel)) (Block.ok.part holds14_13 0 151 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_11 276 3535) (Block.part data14_12 0 284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 276 3535 (by decide +kernel)) (Block.ok.part holds14_12 0 284 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 240 3572) (Block.part data14_11 0 276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 240 3572 (by decide +kernel)) (Block.ok.part holds14_11 0 276 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_8 3670 141) (Block.add data14_9 (Block.part data14_10 0 240)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 3670 141 (by decide +kernel)) (Block.ok.add holds14_9 (Block.ok.part holds14_10 0 240 (by decide +kernel))))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_7 3157 654) (Block.part data14_8 0 3670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 3157 654 (by decide +kernel)) (Block.ok.part holds14_8 0 3670 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_6 2672 1140) (Block.part data14_7 0 3157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 2672 1140 (by decide +kernel)) (Block.ok.part holds14_7 0 3157 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 2237 1574) (Block.part data14_6 0 2672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 2237 1574 (by decide +kernel)) (Block.ok.part holds14_6 0 2672 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 1879 1932) (Block.part data14_5 0 2237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 1879 1932 (by decide +kernel)) (Block.ok.part holds14_5 0 2237 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 1341 2471) (Block.part data14_4 0 1879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 1341 2471 (by decide +kernel)) (Block.ok.part holds14_4 0 1879 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 974 2837) (Block.part data14_3 0 1341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 974 2837 (by decide +kernel)) (Block.ok.part holds14_3 0 1341 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 496 3315) (Block.part data14_2 0 974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 496 3315 (by decide +kernel)) (Block.ok.part holds14_2 0 974 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 496 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_11 3643 113) data13_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 3643 113 (by decide +kernel)) holds13_12)

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_10 3521 235) (Block.part data13_11 0 3643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 3521 235 (by decide +kernel)) (Block.ok.part holds13_11 0 3643 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_9 3361 395) (Block.part data13_10 0 3521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 3361 395 (by decide +kernel)) (Block.ok.part holds13_10 0 3521 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_8 3164 592) (Block.part data13_9 0 3361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3164 592 (by decide +kernel)) (Block.ok.part holds13_9 0 3361 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 2986 770) (Block.part data13_8 0 3164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 2986 770 (by decide +kernel)) (Block.ok.part holds13_8 0 3164 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 2763 993) (Block.part data13_7 0 2986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 2763 993 (by decide +kernel)) (Block.ok.part holds13_7 0 2986 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 2414 1342) (Block.part data13_6 0 2763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 2414 1342 (by decide +kernel)) (Block.ok.part holds13_6 0 2763 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 1881 1875) (Block.part data13_5 0 2414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 1881 1875 (by decide +kernel)) (Block.ok.part holds13_5 0 2414 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1526 2230) (Block.part data13_4 0 1881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1526 2230 (by decide +kernel)) (Block.ok.part holds13_4 0 1881 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1136 2620) (Block.part data13_3 0 1526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1136 2620 (by decide +kernel)) (Block.ok.part holds13_3 0 1526 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 560 3196) (Block.part data13_2 0 1136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 560 3196 (by decide +kernel)) (Block.ok.part holds13_2 0 1136 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 560 (by decide +kernel)))

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.part data12_11 424 3491)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_11 424 3491 (by decide +kernel))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 728 3187) (Block.part data12_11 0 424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 728 3187 (by decide +kernel)) (Block.ok.part holds12_11 0 424 (by decide +kernel)))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 952 2963) (Block.part data12_10 0 728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 952 2963 (by decide +kernel)) (Block.ok.part holds12_10 0 728 (by decide +kernel)))
