module

public import PeakReview.Proofs.Edge16S104S010.Part00020

/-! Terminal root 16. The kernel checks every transition on 164,828 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 3181 771) (Block.part data7_4 0 2945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3181 771 (by decide +kernel)) (Block.ok.part holds7_4 0 2945 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 3457 495) (Block.part data7_3 0 3181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3457 495 (by decide +kernel)) (Block.ok.part holds7_3 0 3181 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 3490 462) (Block.part data7_2 0 3457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3490 462 (by decide +kernel)) (Block.ok.part holds7_2 0 3457 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3772 179) (Block.part data7_1 0 3490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3772 179 (by decide +kernel)) (Block.ok.part holds7_1 0 3490 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3772)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3772 (by decide +kernel))

theorem holds5_27 : Block.ok 16 data5_27 :=
  Block.pass (b := (Block.add (Block.part data6_31 3231 706) data6_32)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_31 3231 706 (by decide +kernel)) holds6_32)

theorem holds5_26 : Block.ok 16 data5_26 :=
  Block.pass (b := (Block.add (Block.part data6_30 2512 1425) (Block.part data6_31 0 3231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_30 2512 1425 (by decide +kernel)) (Block.ok.part holds6_31 0 3231 (by decide +kernel)))

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_29 1817 2120) (Block.part data6_30 0 2512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_29 1817 2120 (by decide +kernel)) (Block.ok.part holds6_30 0 2512 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_28 1148 2789) (Block.part data6_29 0 1817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 1148 2789 (by decide +kernel)) (Block.ok.part holds6_29 0 1817 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_27 591 3346) (Block.part data6_28 0 1148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 591 3346 (by decide +kernel)) (Block.ok.part holds6_28 0 1148 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_25 3792 145) (Block.add data6_26 (Block.part data6_27 0 591)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 3792 145 (by decide +kernel)) (Block.ok.add holds6_26 (Block.ok.part holds6_27 0 591 (by decide +kernel))))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_24 3037 900) (Block.part data6_25 0 3792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 3037 900 (by decide +kernel)) (Block.ok.part holds6_25 0 3792 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_23 2301 1636) (Block.part data6_24 0 3037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 2301 1636 (by decide +kernel)) (Block.ok.part holds6_24 0 3037 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_22 1639 2297) (Block.part data6_23 0 2301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 1639 2297 (by decide +kernel)) (Block.ok.part holds6_23 0 2301 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_21 938 2999) (Block.part data6_22 0 1639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 938 2999 (by decide +kernel)) (Block.ok.part holds6_22 0 1639 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_20 257 3680) (Block.part data6_21 0 938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 257 3680 (by decide +kernel)) (Block.ok.part holds6_21 0 938 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_18 3389 548) (Block.add data6_19 (Block.part data6_20 0 257)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 3389 548 (by decide +kernel)) (Block.ok.add holds6_19 (Block.ok.part holds6_20 0 257 (by decide +kernel))))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 2624 1313) (Block.part data6_18 0 3389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 2624 1313 (by decide +kernel)) (Block.ok.part holds6_18 0 3389 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 1834 2103) (Block.part data6_17 0 2624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1834 2103 (by decide +kernel)) (Block.ok.part holds6_17 0 2624 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_15 872 3065) (Block.part data6_16 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 872 3065 (by decide +kernel)) (Block.ok.part holds6_16 0 1834 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 3667 270) (Block.add data6_14 (Block.part data6_15 0 872)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3667 270 (by decide +kernel)) (Block.ok.add holds6_14 (Block.ok.part holds6_15 0 872 (by decide +kernel))))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 2901 1036) (Block.part data6_13 0 3667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2901 1036 (by decide +kernel)) (Block.ok.part holds6_13 0 3667 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 2289 1647) (Block.part data6_12 0 2901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 2289 1647 (by decide +kernel)) (Block.ok.part holds6_12 0 2901 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 1520 2417) (Block.part data6_11 0 2289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1520 2417 (by decide +kernel)) (Block.ok.part holds6_11 0 2289 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 686 3251) (Block.part data6_10 0 1520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 686 3251 (by decide +kernel)) (Block.ok.part holds6_10 0 1520 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 14 3923) (Block.part data6_9 0 686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 14 3923 (by decide +kernel)) (Block.ok.part holds6_9 0 686 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 3298 639) (Block.add data6_7 (Block.part data6_8 0 14)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 3298 639 (by decide +kernel)) (Block.ok.add holds6_7 (Block.ok.part holds6_8 0 14 (by decide +kernel))))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 2718 1219) (Block.part data6_6 0 3298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2718 1219 (by decide +kernel)) (Block.ok.part holds6_6 0 3298 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 2188 1749) (Block.part data6_5 0 2718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2188 1749 (by decide +kernel)) (Block.ok.part holds6_5 0 2718 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 1687 2250) (Block.part data6_4 0 2188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1687 2250 (by decide +kernel)) (Block.ok.part holds6_4 0 2188 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1231 2706) (Block.part data6_3 0 1687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1231 2706 (by decide +kernel)) (Block.ok.part holds6_3 0 1687 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 666 3271) (Block.part data6_2 0 1231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 666 3271 (by decide +kernel)) (Block.ok.part holds6_2 0 1231 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 666 (by decide +kernel)))

theorem holds4_22 : Block.ok 16 data4_22 :=
  Block.pass (b := (Block.add (Block.part data5_26 3154 785) data5_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_26 3154 785 (by decide +kernel)) holds5_27)

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_25 2200 1738) (Block.part data5_26 0 3154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_25 2200 1738 (by decide +kernel)) (Block.ok.part holds5_26 0 3154 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_24 1318 2621) (Block.part data5_25 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_24 1318 2621 (by decide +kernel)) (Block.ok.part holds5_25 0 2200 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_23 360 3578) (Block.part data5_24 0 1318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 360 3578 (by decide +kernel)) (Block.ok.part holds5_24 0 1318 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_21 3354 584) (Block.add data5_22 (Block.part data5_23 0 360)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 3354 584 (by decide +kernel)) (Block.ok.add holds5_22 (Block.ok.part holds5_23 0 360 (by decide +kernel))))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_20 2505 1434) (Block.part data5_21 0 3354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 2505 1434 (by decide +kernel)) (Block.ok.part holds5_21 0 3354 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_19 1495 2444) (Block.part data5_20 0 2505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 1495 2444 (by decide +kernel)) (Block.ok.part holds5_20 0 2505 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_18 606 3332) (Block.part data5_19 0 1495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 606 3332 (by decide +kernel)) (Block.ok.part holds5_19 0 1495 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_16 3733 205) (Block.add data5_17 (Block.part data5_18 0 606)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 3733 205 (by decide +kernel)) (Block.ok.add holds5_17 (Block.ok.part holds5_18 0 606 (by decide +kernel))))
