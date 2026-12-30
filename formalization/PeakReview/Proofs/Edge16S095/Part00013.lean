module

public import PeakReview.Proofs.Edge16S095.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,600 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part data24_38 2968 995) (Block.part data24_39 0 3503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 2968 995 (by decide +kernel)) (Block.ok.part holds24_39 0 3503 (by decide +kernel)))

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part data24_37 2506 1457) (Block.part data24_38 0 2968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 2506 1457 (by decide +kernel)) (Block.ok.part holds24_38 0 2968 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part data24_36 2193 1770) (Block.part data24_37 0 2506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 2193 1770 (by decide +kernel)) (Block.ok.part holds24_37 0 2506 (by decide +kernel)))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_35 1982 1981) (Block.part data24_36 0 2193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 1982 1981 (by decide +kernel)) (Block.ok.part holds24_36 0 2193 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_34 1742 2221) (Block.part data24_35 0 1982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 1742 2221 (by decide +kernel)) (Block.ok.part holds24_35 0 1982 (by decide +kernel)))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_33 1343 2620) (Block.part data24_34 0 1742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 1343 2620 (by decide +kernel)) (Block.ok.part holds24_34 0 1742 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_32 935 3028) (Block.part data24_33 0 1343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 935 3028 (by decide +kernel)) (Block.ok.part holds24_33 0 1343 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_31 746 3217) (Block.part data24_32 0 935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 746 3217 (by decide +kernel)) (Block.ok.part holds24_32 0 935 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_30 587 3376) (Block.part data24_31 0 746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 587 3376 (by decide +kernel)) (Block.ok.part holds24_31 0 746 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_29 533 3430) (Block.part data24_30 0 587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 533 3430 (by decide +kernel)) (Block.ok.part holds24_30 0 587 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_28 546 3417) (Block.part data24_29 0 533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 546 3417 (by decide +kernel)) (Block.ok.part holds24_29 0 533 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_27 566 3397) (Block.part data24_28 0 546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 566 3397 (by decide +kernel)) (Block.ok.part holds24_28 0 546 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_26 451 3512) (Block.part data24_27 0 566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 451 3512 (by decide +kernel)) (Block.ok.part holds24_27 0 566 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_25 246 3717) (Block.part data24_26 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 246 3717 (by decide +kernel)) (Block.ok.part holds24_26 0 451 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_24 209 3754) (Block.part data24_25 0 246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 209 3754 (by decide +kernel)) (Block.ok.part holds24_25 0 246 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_23 166 3797) (Block.part data24_24 0 209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 166 3797 (by decide +kernel)) (Block.ok.part holds24_24 0 209 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_22 28 3935) (Block.part data24_23 0 166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 28 3935 (by decide +kernel)) (Block.ok.part holds24_23 0 166 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_20 3933 31) (Block.add data24_21 (Block.part data24_22 0 28)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 3933 31 (by decide +kernel)) (Block.ok.add holds24_21 (Block.ok.part holds24_22 0 28 (by decide +kernel))))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.part data24_20 34 3899)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_20 34 3899 (by decide +kernel))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_19 133 3830) (Block.part data24_20 0 34))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 133 3830 (by decide +kernel)) (Block.ok.part holds24_20 0 34 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_18 204 3759) (Block.part data24_19 0 133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 204 3759 (by decide +kernel)) (Block.ok.part holds24_19 0 133 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_17 272 3691) (Block.part data24_18 0 204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 272 3691 (by decide +kernel)) (Block.ok.part holds24_18 0 204 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_16 444 3519) (Block.part data24_17 0 272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 444 3519 (by decide +kernel)) (Block.ok.part holds24_17 0 272 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_15 538 3425) (Block.part data24_16 0 444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 538 3425 (by decide +kernel)) (Block.ok.part holds24_16 0 444 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_14 785 3178) (Block.part data24_15 0 538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 785 3178 (by decide +kernel)) (Block.ok.part holds24_15 0 538 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_13 1181 2782) (Block.part data24_14 0 785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 1181 2782 (by decide +kernel)) (Block.ok.part holds24_14 0 785 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_12 1818 2145) (Block.part data24_13 0 1181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 1818 2145 (by decide +kernel)) (Block.ok.part holds24_13 0 1181 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_11 2297 1666) (Block.part data24_12 0 1818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 2297 1666 (by decide +kernel)) (Block.ok.part holds24_12 0 1818 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_10 2667 1296) (Block.part data24_11 0 2297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 2667 1296 (by decide +kernel)) (Block.ok.part holds24_11 0 2297 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_9 3141 822) (Block.part data24_10 0 2667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 3141 822 (by decide +kernel)) (Block.ok.part holds24_10 0 2667 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_8 3833 130) (Block.part data24_9 0 3141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3833 130 (by decide +kernel)) (Block.ok.part holds24_9 0 3141 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.part data24_8 909 2924)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_8 909 2924 (by decide +kernel))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_7 1616 2347) (Block.part data24_8 0 909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 1616 2347 (by decide +kernel)) (Block.ok.part holds24_8 0 909 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_6 2529 1434) (Block.part data24_7 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 2529 1434 (by decide +kernel)) (Block.ok.part holds24_7 0 1616 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_5 3640 323) (Block.part data24_6 0 2529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 3640 323 (by decide +kernel)) (Block.ok.part holds24_6 0 2529 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.part data24_5 858 2782)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_5 858 2782 (by decide +kernel))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_4 1966 1997) (Block.part data24_5 0 858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1966 1997 (by decide +kernel)) (Block.ok.part holds24_5 0 858 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_3 3153 810) (Block.part data24_4 0 1966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 3153 810 (by decide +kernel)) (Block.ok.part holds24_4 0 1966 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.part data24_3 448 2705)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_3 448 2705 (by decide +kernel))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 1942 2021) (Block.part data24_3 0 448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1942 2021 (by decide +kernel)) (Block.ok.part holds24_3 0 448 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 3331 632) (Block.part data24_2 0 1942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3331 632 (by decide +kernel)) (Block.ok.part holds24_2 0 1942 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.part data24_1 952 2379)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 952 2379 (by decide +kernel))
