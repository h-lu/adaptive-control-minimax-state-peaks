module

public import PeakReview.Proofs.Edge16S107.Part00081

/-! Terminal root 16. The kernel checks every transition on 165,411 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 3318 637) (Block.add data16_18 (Block.part data16_19 0 1200)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 3318 637 (by decide +kernel)) (Block.ok.add holds16_18 (Block.ok.part holds16_19 0 1200 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_16 1419 2535) (Block.part data16_17 0 3318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 1419 2535 (by decide +kernel)) (Block.ok.part holds16_17 0 3318 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 3512 443) (Block.add data16_15 (Block.part data16_16 0 1419)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3512 443 (by decide +kernel)) (Block.ok.add holds16_15 (Block.ok.part holds16_16 0 1419 (by decide +kernel))))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_13 1404 2550) (Block.part data16_14 0 3512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 1404 2550 (by decide +kernel)) (Block.ok.part holds16_14 0 3512 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 3456 499) (Block.add data16_12 (Block.part data16_13 0 1404)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 3456 499 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 1404 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_10 1450 2504) (Block.part data16_11 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1450 2504 (by decide +kernel)) (Block.ok.part holds16_11 0 3456 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 3579 376) (Block.add data16_9 (Block.part data16_10 0 1450)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3579 376 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 1450 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 1712 2242) (Block.part data16_8 0 3579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1712 2242 (by decide +kernel)) (Block.ok.part holds16_8 0 3579 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 3688 267) (Block.add data16_6 (Block.part data16_7 0 1712)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3688 267 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 1712 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1669 2285) (Block.part data16_5 0 3688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1669 2285 (by decide +kernel)) (Block.ok.part holds16_5 0 3688 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3834 121) (Block.add data16_3 (Block.part data16_4 0 1669)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3834 121 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1669 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1872 2082) (Block.part data16_2 0 3834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1872 2082 (by decide +kernel)) (Block.ok.part holds16_2 0 3834 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1872 (by decide +kernel)))

theorem holds14_23 : Block.ok 16 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_31 2787 1218) data15_32)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_31 2787 1218 (by decide +kernel)) holds15_32)

theorem holds14_22 : Block.ok 16 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_30 1537 2468) (Block.part data15_31 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 1537 2468 (by decide +kernel)) (Block.ok.part holds15_31 0 2787 (by decide +kernel)))

theorem holds14_21 : Block.ok 16 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_29 266 3739) (Block.part data15_30 0 1537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 266 3739 (by decide +kernel)) (Block.ok.part holds15_30 0 1537 (by decide +kernel)))

theorem holds14_20 : Block.ok 16 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_27 2967 1038) (Block.add data15_28 (Block.part data15_29 0 266)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 2967 1038 (by decide +kernel)) (Block.ok.add holds15_28 (Block.ok.part holds15_29 0 266 (by decide +kernel))))

theorem holds14_19 : Block.ok 16 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_26 1508 2497) (Block.part data15_27 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 1508 2497 (by decide +kernel)) (Block.ok.part holds15_27 0 2967 (by decide +kernel)))

theorem holds14_18 : Block.ok 16 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_25 224 3781) (Block.part data15_26 0 1508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 224 3781 (by decide +kernel)) (Block.ok.part holds15_26 0 1508 (by decide +kernel)))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_23 2757 1248) (Block.add data15_24 (Block.part data15_25 0 224)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 2757 1248 (by decide +kernel)) (Block.ok.add holds15_24 (Block.ok.part holds15_25 0 224 (by decide +kernel))))

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_22 1297 2707) (Block.part data15_23 0 2757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 1297 2707 (by decide +kernel)) (Block.ok.part holds15_23 0 2757 (by decide +kernel)))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_20 3762 243) (Block.add data15_21 (Block.part data15_22 0 1297)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 3762 243 (by decide +kernel)) (Block.ok.add holds15_21 (Block.ok.part holds15_22 0 1297 (by decide +kernel))))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_19 2271 1734) (Block.part data15_20 0 3762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 2271 1734 (by decide +kernel)) (Block.ok.part holds15_20 0 3762 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_18 704 3301) (Block.part data15_19 0 2271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 704 3301 (by decide +kernel)) (Block.ok.part holds15_19 0 2271 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 3236 769) (Block.add data15_17 (Block.part data15_18 0 704)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 3236 769 (by decide +kernel)) (Block.ok.add holds15_17 (Block.ok.part holds15_18 0 704 (by decide +kernel))))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 1588 2417) (Block.part data15_16 0 3236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 1588 2417 (by decide +kernel)) (Block.ok.part holds15_16 0 3236 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_14 130 3875) (Block.part data15_15 0 1588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 130 3875 (by decide +kernel)) (Block.ok.part holds15_15 0 1588 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 2543 1462) (Block.add data15_13 (Block.part data15_14 0 130)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 2543 1462 (by decide +kernel)) (Block.ok.add holds15_13 (Block.ok.part holds15_14 0 130 (by decide +kernel))))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 1017 2987) (Block.part data15_12 0 2543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 1017 2987 (by decide +kernel)) (Block.ok.part holds15_12 0 2543 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 3445 560) (Block.add data15_10 (Block.part data15_11 0 1017)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 3445 560 (by decide +kernel)) (Block.ok.add holds15_10 (Block.ok.part holds15_11 0 1017 (by decide +kernel))))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 1798 2207) (Block.part data15_9 0 3445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1798 2207 (by decide +kernel)) (Block.ok.part holds15_9 0 3445 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_7 164 3841) (Block.part data15_8 0 1798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 164 3841 (by decide +kernel)) (Block.ok.part holds15_8 0 1798 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 2515 1490) (Block.add data15_6 (Block.part data15_7 0 164)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2515 1490 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 164 (by decide +kernel))))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 888 3117) (Block.part data15_5 0 2515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 888 3117 (by decide +kernel)) (Block.ok.part holds15_5 0 2515 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3212 793) (Block.add data15_3 (Block.part data15_4 0 888)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3212 793 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 888 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1560 2445) (Block.part data15_2 0 3212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1560 2445 (by decide +kernel)) (Block.ok.part holds15_2 0 3212 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1560 (by decide +kernel)))

theorem holds13_17 : Block.ok 16 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_22 2875 1021) data14_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 2875 1021 (by decide +kernel)) holds14_23)

theorem holds13_16 : Block.ok 16 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_21 1929 1968) (Block.part data14_22 0 2875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 1929 1968 (by decide +kernel)) (Block.ok.part holds14_22 0 2875 (by decide +kernel)))

theorem holds13_15 : Block.ok 16 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_20 828 3068) (Block.part data14_21 0 1929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 828 3068 (by decide +kernel)) (Block.ok.part holds14_21 0 1929 (by decide +kernel)))

theorem holds13_14 : Block.ok 16 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_18 3622 274) (Block.add data14_19 (Block.part data14_20 0 828)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 3622 274 (by decide +kernel)) (Block.ok.add holds14_19 (Block.ok.part holds14_20 0 828 (by decide +kernel))))

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_17 2496 1400) (Block.part data14_18 0 3622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 2496 1400 (by decide +kernel)) (Block.ok.part holds14_18 0 3622 (by decide +kernel)))
