module

public import PeakReview.Proofs.Press22.Part00128

/-! Terminal root 22. The kernel checks every transition on 146,309 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_4 : Block.ok 22 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_5 968 3061) (Block.part data26_6 0 2188))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 968 3061 (by decide +kernel)) (Block.ok.part holds26_6 0 2188 (by decide +kernel)))

theorem holds25_3 : Block.ok 22 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_3 3782 247) (Block.add data26_4 (Block.part data26_5 0 968)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 3782 247 (by decide +kernel)) (Block.ok.add holds26_4 (Block.ok.part holds26_5 0 968 (by decide +kernel))))

theorem holds25_2 : Block.ok 22 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 2519 1510) (Block.part data26_3 0 3782))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2519 1510 (by decide +kernel)) (Block.ok.part holds26_3 0 3782 (by decide +kernel)))

theorem holds25_1 : Block.ok 22 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 1251 2778) (Block.part data26_2 0 2519))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1251 2778 (by decide +kernel)) (Block.ok.part holds26_2 0 2519 (by decide +kernel)))

theorem holds25_0 : Block.ok 22 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 1251))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 1251 (by decide +kernel)))

theorem holds24_24 : Block.ok 22 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_32 2556 1528) data25_33)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 2556 1528 (by decide +kernel)) holds25_33)

theorem holds24_23 : Block.ok 22 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_31 1167 2916) (Block.part data25_32 0 2556))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 1167 2916 (by decide +kernel)) (Block.ok.part holds25_32 0 2556 (by decide +kernel)))

theorem holds24_22 : Block.ok 22 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_29 4066 17) (Block.add data25_30 (Block.part data25_31 0 1167)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 4066 17 (by decide +kernel)) (Block.ok.add holds25_30 (Block.ok.part holds25_31 0 1167 (by decide +kernel))))

theorem holds24_21 : Block.ok 22 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_28 2690 1394) (Block.part data25_29 0 4066))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 2690 1394 (by decide +kernel)) (Block.ok.part holds25_29 0 4066 (by decide +kernel)))

theorem holds24_20 : Block.ok 22 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_27 1363 2721) (Block.part data25_28 0 2690))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 1363 2721 (by decide +kernel)) (Block.ok.part holds25_28 0 2690 (by decide +kernel)))

theorem holds24_19 : Block.ok 22 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_25 4000 84) (Block.add data25_26 (Block.part data25_27 0 1363)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 4000 84 (by decide +kernel)) (Block.ok.add holds25_26 (Block.ok.part holds25_27 0 1363 (by decide +kernel))))

theorem holds24_18 : Block.ok 22 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_24 2654 1429) (Block.part data25_25 0 4000))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 2654 1429 (by decide +kernel)) (Block.ok.part holds25_25 0 4000 (by decide +kernel)))

theorem holds24_17 : Block.ok 22 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_23 1243 2841) (Block.part data25_24 0 2654))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 1243 2841 (by decide +kernel)) (Block.ok.part holds25_24 0 2654 (by decide +kernel)))

theorem holds24_16 : Block.ok 22 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_21 3751 332) (Block.add data25_22 (Block.part data25_23 0 1243)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 3751 332 (by decide +kernel)) (Block.ok.add holds25_22 (Block.ok.part holds25_23 0 1243 (by decide +kernel))))

theorem holds24_15 : Block.ok 22 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_20 2130 1954) (Block.part data25_21 0 3751))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 2130 1954 (by decide +kernel)) (Block.ok.part holds25_21 0 3751 (by decide +kernel)))

theorem holds24_14 : Block.ok 22 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_19 596 3487) (Block.part data25_20 0 2130))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 596 3487 (by decide +kernel)) (Block.ok.part holds25_20 0 2130 (by decide +kernel)))

theorem holds24_13 : Block.ok 22 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_17 3023 1060) (Block.add data25_18 (Block.part data25_19 0 596)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 3023 1060 (by decide +kernel)) (Block.ok.add holds25_18 (Block.ok.part holds25_19 0 596 (by decide +kernel))))

theorem holds24_12 : Block.ok 22 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_16 1320 2764) (Block.part data25_17 0 3023))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 1320 2764 (by decide +kernel)) (Block.ok.part holds25_17 0 3023 (by decide +kernel)))

theorem holds24_11 : Block.ok 22 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_14 3824 259) (Block.add data25_15 (Block.part data25_16 0 1320)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 3824 259 (by decide +kernel)) (Block.ok.add holds25_15 (Block.ok.part holds25_16 0 1320 (by decide +kernel))))

theorem holds24_10 : Block.ok 22 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_13 2154 1930) (Block.part data25_14 0 3824))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 2154 1930 (by decide +kernel)) (Block.ok.part holds25_14 0 3824 (by decide +kernel)))

theorem holds24_9 : Block.ok 22 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_12 656 3427) (Block.part data25_13 0 2154))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 656 3427 (by decide +kernel)) (Block.ok.part holds25_13 0 2154 (by decide +kernel)))

theorem holds24_8 : Block.ok 22 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_10 3192 892) (Block.add data25_11 (Block.part data25_12 0 656)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 3192 892 (by decide +kernel)) (Block.ok.add holds25_11 (Block.ok.part holds25_12 0 656 (by decide +kernel))))

theorem holds24_7 : Block.ok 22 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_9 1714 2369) (Block.part data25_10 0 3192))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 1714 2369 (by decide +kernel)) (Block.ok.part holds25_10 0 3192 (by decide +kernel)))

theorem holds24_6 : Block.ok 22 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_8 84 4000) (Block.part data25_9 0 1714))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 84 4000 (by decide +kernel)) (Block.ok.part holds25_9 0 1714 (by decide +kernel)))

theorem holds24_5 : Block.ok 22 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_6 2819 1265) (Block.add data25_7 (Block.part data25_8 0 84)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 2819 1265 (by decide +kernel)) (Block.ok.add holds25_7 (Block.ok.part holds25_8 0 84 (by decide +kernel))))

theorem holds24_4 : Block.ok 22 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_5 1442 2642) (Block.part data25_6 0 2819))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1442 2642 (by decide +kernel)) (Block.ok.part holds25_6 0 2819 (by decide +kernel)))

theorem holds24_3 : Block.ok 22 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_4 65 4018) (Block.part data25_5 0 1442))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 65 4018 (by decide +kernel)) (Block.ok.part holds25_5 0 1442 (by decide +kernel)))

theorem holds24_2 : Block.ok 22 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 2827 1256) (Block.add data25_3 (Block.part data25_4 0 65)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2827 1256 (by decide +kernel)) (Block.ok.add holds25_3 (Block.ok.part holds25_4 0 65 (by decide +kernel))))

theorem holds24_1 : Block.ok 22 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 1452 2632) (Block.part data25_2 0 2827))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 1452 2632 (by decide +kernel)) (Block.ok.part holds25_2 0 2827 (by decide +kernel)))

theorem holds24_0 : Block.ok 22 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 1452))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 1452 (by decide +kernel)))

theorem holds23_21 : Block.ok 22 data23_21 :=
  Block.pass (b := (Block.part data24_24 273 3805)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_24 273 3805 (by decide +kernel))

theorem holds23_20 : Block.ok 22 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_23 241 3837) (Block.part data24_24 0 273))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 241 3837 (by decide +kernel)) (Block.ok.part holds24_24 0 273 (by decide +kernel)))

theorem holds23_19 : Block.ok 22 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_22 94 3984) (Block.part data24_23 0 241))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 94 3984 (by decide +kernel)) (Block.ok.part holds24_23 0 241 (by decide +kernel)))

theorem holds23_18 : Block.ok 22 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_21 1 4077) (Block.part data24_22 0 94))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 1 4077 (by decide +kernel)) (Block.ok.part holds24_22 0 94 (by decide +kernel)))

theorem holds23_17 : Block.ok 22 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_19 3659 419) (Block.add data24_20 (Block.part data24_21 0 1)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 3659 419 (by decide +kernel)) (Block.ok.add holds24_20 (Block.ok.part holds24_21 0 1 (by decide +kernel))))

theorem holds23_16 : Block.ok 22 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_18 3262 816) (Block.part data24_19 0 3659))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 3262 816 (by decide +kernel)) (Block.ok.part holds24_19 0 3659 (by decide +kernel)))
