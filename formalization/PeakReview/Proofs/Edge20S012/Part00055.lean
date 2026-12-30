module

public import PeakReview.Proofs.Edge20S012.Part00048

/-! Terminal root 20. The kernel checks every transition on 165,928 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 2872 1092) (Block.part data14_8 0 3935))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 2872 1092 (by decide +kernel)) (Block.ok.part holds14_8 0 3935 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 1791 2173) (Block.part data14_7 0 2872))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 1791 2173 (by decide +kernel)) (Block.ok.part holds14_7 0 2872 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 634 3330) (Block.part data14_6 0 1791))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 634 3330 (by decide +kernel)) (Block.ok.part holds14_6 0 1791 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3472 492) (Block.add data14_4 (Block.part data14_5 0 634)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3472 492 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 634 (by decide +kernel))))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2328 1636) (Block.part data14_3 0 3472))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2328 1636 (by decide +kernel)) (Block.ok.part holds14_3 0 3472 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1082 2882) (Block.part data14_2 0 2328))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1082 2882 (by decide +kernel)) (Block.ok.part holds14_2 0 2328 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1082))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1082 (by decide +kernel)))

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_20 3027 830) data13_21)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_20 3027 830 (by decide +kernel)) holds13_21)

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_19 1989 1868) (Block.part data13_20 0 3027))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_19 1989 1868 (by decide +kernel)) (Block.ok.part holds13_20 0 3027 (by decide +kernel)))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_18 910 2947) (Block.part data13_19 0 1989))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_18 910 2947 (by decide +kernel)) (Block.ok.part holds13_19 0 1989 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_16 3690 167) (Block.add data13_17 (Block.part data13_18 0 910)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 3690 167 (by decide +kernel)) (Block.ok.add holds13_17 (Block.ok.part holds13_18 0 910 (by decide +kernel))))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_15 2503 1354) (Block.part data13_16 0 3690))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 2503 1354 (by decide +kernel)) (Block.ok.part holds13_16 0 3690 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_14 1187 2670) (Block.part data13_15 0 2503))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 1187 2670 (by decide +kernel)) (Block.ok.part holds13_15 0 2503 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 3801 56) (Block.add data13_13 (Block.part data13_14 0 1187)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 3801 56 (by decide +kernel)) (Block.ok.add holds13_13 (Block.ok.part holds13_14 0 1187 (by decide +kernel))))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 2496 1361) (Block.part data13_12 0 3801))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 2496 1361 (by decide +kernel)) (Block.ok.part holds13_12 0 3801 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_10 1442 2415) (Block.part data13_11 0 2496))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 1442 2415 (by decide +kernel)) (Block.ok.part holds13_11 0 2496 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_9 493 3364) (Block.part data13_10 0 1442))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 493 3364 (by decide +kernel)) (Block.ok.part holds13_10 0 1442 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 3412 445) (Block.add data13_8 (Block.part data13_9 0 493)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 3412 445 (by decide +kernel)) (Block.ok.add holds13_8 (Block.ok.part holds13_9 0 493 (by decide +kernel))))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 2411 1446) (Block.part data13_7 0 3412))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 2411 1446 (by decide +kernel)) (Block.ok.part holds13_7 0 3412 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_5 1199 2658) (Block.part data13_6 0 2411))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 1199 2658 (by decide +kernel)) (Block.ok.part holds13_6 0 2411 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_4 7 3849) (Block.part data13_5 0 1199))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 7 3849 (by decide +kernel)) (Block.ok.part holds13_5 0 1199 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 2579 1278) (Block.add data13_3 (Block.part data13_4 0 7)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2579 1278 (by decide +kernel)) (Block.ok.add holds13_3 (Block.ok.part holds13_4 0 7 (by decide +kernel))))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1257 2600) (Block.part data13_2 0 2579))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1257 2600 (by decide +kernel)) (Block.ok.part holds13_2 0 2579 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1257))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1257 (by decide +kernel)))

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.part data12_16 4 4013)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_16 4 4013 (by decide +kernel))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_14 3950 66) (Block.add data12_15 (Block.part data12_16 0 4)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 3950 66 (by decide +kernel)) (Block.ok.add holds12_15 (Block.ok.part holds12_16 0 4 (by decide +kernel))))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_13 3806 210) (Block.part data12_14 0 3950))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 3806 210 (by decide +kernel)) (Block.ok.part holds12_14 0 3950 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_12 3588 428) (Block.part data12_13 0 3806))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 3588 428 (by decide +kernel)) (Block.ok.part holds12_13 0 3806 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_11 3284 733) (Block.part data12_12 0 3588))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 3284 733 (by decide +kernel)) (Block.ok.part holds12_12 0 3588 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 3063 953) (Block.part data12_11 0 3284))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 3063 953 (by decide +kernel)) (Block.ok.part holds12_11 0 3284 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 2788 1228) (Block.part data12_10 0 3063))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 2788 1228 (by decide +kernel)) (Block.ok.part holds12_10 0 3063 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 2455 1561) (Block.part data12_9 0 2788))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 2455 1561 (by decide +kernel)) (Block.ok.part holds12_9 0 2788 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 2019 1997) (Block.part data12_8 0 2455))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 2019 1997 (by decide +kernel)) (Block.ok.part holds12_8 0 2455 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1603 2413) (Block.part data12_7 0 2019))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1603 2413 (by decide +kernel)) (Block.ok.part holds12_7 0 2019 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 1445 2572) (Block.part data12_6 0 1603))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1445 2572 (by decide +kernel)) (Block.ok.part holds12_6 0 1603 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 1376 2640) (Block.part data12_5 0 1445))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1376 2640 (by decide +kernel)) (Block.ok.part holds12_5 0 1445 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 1111 2905) (Block.part data12_4 0 1376))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 1111 2905 (by decide +kernel)) (Block.ok.part holds12_4 0 1376 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 727 3289) (Block.part data12_3 0 1111))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 727 3289 (by decide +kernel)) (Block.ok.part holds12_3 0 1111 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 354 3662) (Block.part data12_2 0 727))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 354 3662 (by decide +kernel)) (Block.ok.part holds12_2 0 727 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 354))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 354 (by decide +kernel)))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.part data11_15 384 3546)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_15 384 3546 (by decide +kernel))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_14 865 3064) (Block.part data11_15 0 384))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 865 3064 (by decide +kernel)) (Block.ok.part holds11_15 0 384 (by decide +kernel)))
