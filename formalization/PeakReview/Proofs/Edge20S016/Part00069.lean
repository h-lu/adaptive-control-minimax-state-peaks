module

public import PeakReview.Proofs.Edge20S016.Part00062

/-! Terminal root 20. The kernel checks every transition on 165,984 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_24 : Block.ok 20 data13_24 :=
  Block.pass (b := (Block.add (Block.part data14_31 3624 368) (Block.add data14_32 (Block.part data14_33 0 746)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_31 3624 368 (by decide +kernel)) (Block.ok.add holds14_32 (Block.ok.part holds14_33 0 746 (by decide +kernel))))

theorem holds13_23 : Block.ok 20 data13_23 :=
  Block.pass (b := (Block.add (Block.part data14_30 2272 1719) (Block.part data14_31 0 3624))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_30 2272 1719 (by decide +kernel)) (Block.ok.part holds14_31 0 3624 (by decide +kernel)))

theorem holds13_22 : Block.ok 20 data13_22 :=
  Block.pass (b := (Block.add (Block.part data14_29 931 3060) (Block.part data14_30 0 2272))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_29 931 3060 (by decide +kernel)) (Block.ok.part holds14_30 0 2272 (by decide +kernel)))

theorem holds13_21 : Block.ok 20 data13_21 :=
  Block.pass (b := (Block.add (Block.part data14_27 3500 491) (Block.add data14_28 (Block.part data14_29 0 931)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_27 3500 491 (by decide +kernel)) (Block.ok.add holds14_28 (Block.ok.part holds14_29 0 931 (by decide +kernel))))

theorem holds13_20 : Block.ok 20 data13_20 :=
  Block.pass (b := (Block.add (Block.part data14_26 2261 1730) (Block.part data14_27 0 3500))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_26 2261 1730 (by decide +kernel)) (Block.ok.part holds14_27 0 3500 (by decide +kernel)))

theorem holds13_19 : Block.ok 20 data13_19 :=
  Block.pass (b := (Block.add (Block.part data14_25 1267 2724) (Block.part data14_26 0 2261))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_25 1267 2724 (by decide +kernel)) (Block.ok.part holds14_26 0 2261 (by decide +kernel)))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_24 253 3738) (Block.part data14_25 0 1267))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_24 253 3738 (by decide +kernel)) (Block.ok.part holds14_25 0 1267 (by decide +kernel)))

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_22 3204 787) (Block.add data14_23 (Block.part data14_24 0 253)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_22 3204 787 (by decide +kernel)) (Block.ok.add holds14_23 (Block.ok.part holds14_24 0 253 (by decide +kernel))))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_21 2026 1965) (Block.part data14_22 0 3204))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 2026 1965 (by decide +kernel)) (Block.ok.part holds14_22 0 3204 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_20 676 3316) (Block.part data14_21 0 2026))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 676 3316 (by decide +kernel)) (Block.ok.part holds14_21 0 2026 (by decide +kernel)))

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_18 3305 686) (Block.add data14_19 (Block.part data14_20 0 676)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 3305 686 (by decide +kernel)) (Block.ok.add holds14_19 (Block.ok.part holds14_20 0 676 (by decide +kernel))))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_17 1846 2145) (Block.part data14_18 0 3305))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 1846 2145 (by decide +kernel)) (Block.ok.part holds14_18 0 3305 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_16 504 3487) (Block.part data14_17 0 1846))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 504 3487 (by decide +kernel)) (Block.ok.part holds14_17 0 1846 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 3010 981) (Block.add data14_15 (Block.part data14_16 0 504)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 3010 981 (by decide +kernel)) (Block.ok.add holds14_15 (Block.ok.part holds14_16 0 504 (by decide +kernel))))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 1706 2285) (Block.part data14_14 0 3010))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1706 2285 (by decide +kernel)) (Block.ok.part holds14_14 0 3010 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 411 3580) (Block.part data14_13 0 1706))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 411 3580 (by decide +kernel)) (Block.ok.part holds14_13 0 1706 (by decide +kernel)))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 3054 938) (Block.add data14_11 (Block.part data14_12 0 411)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3054 938 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 411 (by decide +kernel))))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 1702 2289) (Block.part data14_10 0 3054))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 1702 2289 (by decide +kernel)) (Block.ok.part holds14_10 0 3054 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 319 3672) (Block.part data14_9 0 1702))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 319 3672 (by decide +kernel)) (Block.ok.part holds14_9 0 1702 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 2822 1169) (Block.add data14_7 (Block.part data14_8 0 319)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 2822 1169 (by decide +kernel)) (Block.ok.add holds14_7 (Block.ok.part holds14_8 0 319 (by decide +kernel))))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 1406 2585) (Block.part data14_6 0 2822))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 1406 2585 (by decide +kernel)) (Block.ok.part holds14_6 0 2822 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 44 3947) (Block.part data14_5 0 1406))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 44 3947 (by decide +kernel)) (Block.ok.part holds14_5 0 1406 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2633 1358) (Block.add data14_3 (Block.part data14_4 0 44)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2633 1358 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 44 (by decide +kernel))))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1297 2694) (Block.part data14_2 0 2633))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1297 2694 (by decide +kernel)) (Block.ok.part holds14_2 0 2633 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1297))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1297 (by decide +kernel)))

theorem holds12_24 : Block.ok 20 data12_24 :=
  Block.pass (b := (Block.add (Block.part data13_30 3234 709) data13_31)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_30 3234 709 (by decide +kernel)) holds13_31)

theorem holds12_23 : Block.ok 20 data12_23 :=
  Block.pass (b := (Block.add (Block.part data13_29 2203 1740) (Block.part data13_30 0 3234))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_29 2203 1740 (by decide +kernel)) (Block.ok.part holds13_30 0 3234 (by decide +kernel)))

theorem holds12_22 : Block.ok 20 data12_22 :=
  Block.pass (b := (Block.add (Block.part data13_28 1291 2652) (Block.part data13_29 0 2203))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_28 1291 2652 (by decide +kernel)) (Block.ok.part holds13_29 0 2203 (by decide +kernel)))

theorem holds12_21 : Block.ok 20 data12_21 :=
  Block.pass (b := (Block.add (Block.part data13_27 336 3607) (Block.part data13_28 0 1291))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_27 336 3607 (by decide +kernel)) (Block.ok.part holds13_28 0 1291 (by decide +kernel)))

theorem holds12_20 : Block.ok 20 data12_20 :=
  Block.pass (b := (Block.add (Block.part data13_25 3316 627) (Block.add data13_26 (Block.part data13_27 0 336)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_25 3316 627 (by decide +kernel)) (Block.ok.add holds13_26 (Block.ok.part holds13_27 0 336 (by decide +kernel))))

theorem holds12_19 : Block.ok 20 data12_19 :=
  Block.pass (b := (Block.add (Block.part data13_24 2278 1665) (Block.part data13_25 0 3316))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_24 2278 1665 (by decide +kernel)) (Block.ok.part holds13_25 0 3316 (by decide +kernel)))

theorem holds12_18 : Block.ok 20 data12_18 :=
  Block.pass (b := (Block.add (Block.part data13_23 1382 2561) (Block.part data13_24 0 2278))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_23 1382 2561 (by decide +kernel)) (Block.ok.part holds13_24 0 2278 (by decide +kernel)))

theorem holds12_17 : Block.ok 20 data12_17 :=
  Block.pass (b := (Block.add (Block.part data13_22 219 3724) (Block.part data13_23 0 1382))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_22 219 3724 (by decide +kernel)) (Block.ok.part holds13_23 0 1382 (by decide +kernel)))

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_20 2977 966) (Block.add data13_21 (Block.part data13_22 0 219)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_20 2977 966 (by decide +kernel)) (Block.ok.add holds13_21 (Block.ok.part holds13_22 0 219 (by decide +kernel))))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_19 2029 1914) (Block.part data13_20 0 2977))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_19 2029 1914 (by decide +kernel)) (Block.ok.part holds13_20 0 2977 (by decide +kernel)))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_18 1149 2794) (Block.part data13_19 0 2029))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_18 1149 2794 (by decide +kernel)) (Block.ok.part holds13_19 0 2029 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_17 225 3718) (Block.part data13_18 0 1149))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 225 3718 (by decide +kernel)) (Block.ok.part holds13_18 0 1149 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_15 3314 630) (Block.add data13_16 (Block.part data13_17 0 225)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 3314 630 (by decide +kernel)) (Block.ok.add holds13_16 (Block.ok.part holds13_17 0 225 (by decide +kernel))))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_14 2252 1691) (Block.part data13_15 0 3314))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 2252 1691 (by decide +kernel)) (Block.ok.part holds13_15 0 3314 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_13 1043 2900) (Block.part data13_14 0 2252))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 1043 2900 (by decide +kernel)) (Block.ok.part holds13_14 0 2252 (by decide +kernel)))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 3818 125) (Block.add data13_12 (Block.part data13_13 0 1043)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 3818 125 (by decide +kernel)) (Block.ok.add holds13_12 (Block.ok.part holds13_13 0 1043 (by decide +kernel))))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_10 2657 1286) (Block.part data13_11 0 3818))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 2657 1286 (by decide +kernel)) (Block.ok.part holds13_11 0 3818 (by decide +kernel)))
