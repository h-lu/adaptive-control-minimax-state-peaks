module

public import PeakReview.Proofs.Edge20S003.Part00034

/-! Terminal root 20. The kernel checks every transition on 164,636 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_8 1060 2919) (Block.part data16_9 0 1250))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1060 2919 (by decide +kernel)) (Block.ok.part holds16_9 0 1250 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 849 3130) (Block.part data16_8 0 1060))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 849 3130 (by decide +kernel)) (Block.ok.part holds16_8 0 1060 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 717 3262) (Block.part data16_7 0 849))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 717 3262 (by decide +kernel)) (Block.ok.part holds16_7 0 849 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 620 3358) (Block.part data16_6 0 717))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 620 3358 (by decide +kernel)) (Block.ok.part holds16_6 0 717 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 476 3503) (Block.part data16_5 0 620))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 476 3503 (by decide +kernel)) (Block.ok.part holds16_5 0 620 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 369 3610) (Block.part data16_4 0 476))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 369 3610 (by decide +kernel)) (Block.ok.part holds16_4 0 476 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 155 3824) (Block.part data16_3 0 369))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 155 3824 (by decide +kernel)) (Block.ok.part holds16_3 0 369 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 69 3910) (Block.part data16_2 0 155))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 69 3910 (by decide +kernel)) (Block.ok.part holds16_2 0 155 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 69))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 69 (by decide +kernel)))

theorem holds14_25 : Block.ok 20 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_27 3308 653) data15_28)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 3308 653 (by decide +kernel)) holds15_28)

theorem holds14_24 : Block.ok 20 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_26 2752 1209) (Block.part data15_27 0 3308))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 2752 1209 (by decide +kernel)) (Block.ok.part holds15_27 0 3308 (by decide +kernel)))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_25 2200 1761) (Block.part data15_26 0 2752))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 2200 1761 (by decide +kernel)) (Block.ok.part holds15_26 0 2752 (by decide +kernel)))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_24 1618 2342) (Block.part data15_25 0 2200))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 1618 2342 (by decide +kernel)) (Block.ok.part holds15_25 0 2200 (by decide +kernel)))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_23 1065 2896) (Block.part data15_24 0 1618))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 1065 2896 (by decide +kernel)) (Block.ok.part holds15_24 0 1618 (by decide +kernel)))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_22 572 3389) (Block.part data15_23 0 1065))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 572 3389 (by decide +kernel)) (Block.ok.part holds15_23 0 1065 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_21 9 3952) (Block.part data15_22 0 572))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 9 3952 (by decide +kernel)) (Block.ok.part holds15_22 0 572 (by decide +kernel)))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_19 3462 498) (Block.add data15_20 (Block.part data15_21 0 9)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 3462 498 (by decide +kernel)) (Block.ok.add holds15_20 (Block.ok.part holds15_21 0 9 (by decide +kernel))))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_18 3060 901) (Block.part data15_19 0 3462))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 3060 901 (by decide +kernel)) (Block.ok.part holds15_19 0 3462 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_17 2601 1360) (Block.part data15_18 0 3060))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 2601 1360 (by decide +kernel)) (Block.ok.part holds15_18 0 3060 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_16 2014 1947) (Block.part data15_17 0 2601))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 2014 1947 (by decide +kernel)) (Block.ok.part holds15_17 0 2601 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_15 1401 2560) (Block.part data15_16 0 2014))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 1401 2560 (by decide +kernel)) (Block.ok.part holds15_16 0 2014 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_14 790 3170) (Block.part data15_15 0 1401))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 790 3170 (by decide +kernel)) (Block.ok.part holds15_15 0 1401 (by decide +kernel)))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_13 306 3655) (Block.part data15_14 0 790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 306 3655 (by decide +kernel)) (Block.ok.part holds15_14 0 790 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_11 3794 167) (Block.add data15_12 (Block.part data15_13 0 306)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3794 167 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 306 (by decide +kernel))))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_10 3439 522) (Block.part data15_11 0 3794))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 3439 522 (by decide +kernel)) (Block.ok.part holds15_11 0 3794 (by decide +kernel)))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_9 3115 845) (Block.part data15_10 0 3439))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 3115 845 (by decide +kernel)) (Block.ok.part holds15_10 0 3439 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_8 2797 1164) (Block.part data15_9 0 3115))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2797 1164 (by decide +kernel)) (Block.ok.part holds15_9 0 3115 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_7 2463 1498) (Block.part data15_8 0 2797))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 2463 1498 (by decide +kernel)) (Block.ok.part holds15_8 0 2797 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_6 2198 1763) (Block.part data15_7 0 2463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2198 1763 (by decide +kernel)) (Block.ok.part holds15_7 0 2463 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 1960 2001) (Block.part data15_6 0 2198))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 1960 2001 (by decide +kernel)) (Block.ok.part holds15_6 0 2198 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 1673 2287) (Block.part data15_5 0 1960))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1673 2287 (by decide +kernel)) (Block.ok.part holds15_5 0 1960 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1329 2632) (Block.part data15_4 0 1673))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1329 2632 (by decide +kernel)) (Block.ok.part holds15_4 0 1673 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 937 3024) (Block.part data15_3 0 1329))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 937 3024 (by decide +kernel)) (Block.ok.part holds15_3 0 1329 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 457 3504) (Block.part data15_2 0 937))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 457 3504 (by decide +kernel)) (Block.ok.part holds15_2 0 937 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 457))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 457 (by decide +kernel)))

theorem holds13_20 : Block.ok 20 data13_20 :=
  Block.pass (b := (Block.add (Block.part data14_24 2934 947) data14_25)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_24 2934 947 (by decide +kernel)) holds14_25)

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_23 1989 1892) (Block.part data14_24 0 2934))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_23 1989 1892 (by decide +kernel)) (Block.ok.part holds14_24 0 2934 (by decide +kernel)))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_22 1055 2826) (Block.part data14_23 0 1989))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 1055 2826 (by decide +kernel)) (Block.ok.part holds14_23 0 1989 (by decide +kernel)))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_21 95 3786) (Block.part data14_22 0 1055))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 95 3786 (by decide +kernel)) (Block.ok.part holds14_22 0 1055 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_19 3020 861) (Block.add data14_20 (Block.part data14_21 0 95)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 3020 861 (by decide +kernel)) (Block.ok.add holds14_20 (Block.ok.part holds14_21 0 95 (by decide +kernel))))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_18 2160 1721) (Block.part data14_19 0 3020))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 2160 1721 (by decide +kernel)) (Block.ok.part holds14_19 0 3020 (by decide +kernel)))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_17 1290 2590) (Block.part data14_18 0 2160))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 1290 2590 (by decide +kernel)) (Block.ok.part holds14_18 0 2160 (by decide +kernel)))
