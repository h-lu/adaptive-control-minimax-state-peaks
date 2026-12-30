module

public import PeakReview.Proofs.Press18.Part00013

/-! Terminal root 18. The kernel checks every transition on 145,331 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press18
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds32_16 : Block.ok 18 data32_16 :=
  Block.pass (b := (Block.part data33_14 233 3846)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_14 233 3846 (by decide +kernel))

theorem holds32_15 : Block.ok 18 data32_15 :=
  Block.pass (b := (Block.add (Block.part data33_13 290 3789) (Block.part data33_14 0 233))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_13 290 3789 (by decide +kernel)) (Block.ok.part holds33_14 0 233 (by decide +kernel)))

theorem holds32_14 : Block.ok 18 data32_14 :=
  Block.pass (b := (Block.add (Block.part data33_12 680 3398) (Block.part data33_13 0 290))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_12 680 3398 (by decide +kernel)) (Block.ok.part holds33_13 0 290 (by decide +kernel)))

theorem holds32_13 : Block.ok 18 data32_13 :=
  Block.pass (b := (Block.add (Block.part data33_11 1099 2980) (Block.part data33_12 0 680))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_11 1099 2980 (by decide +kernel)) (Block.ok.part holds33_12 0 680 (by decide +kernel)))

theorem holds32_12 : Block.ok 18 data32_12 :=
  Block.pass (b := (Block.add (Block.part data33_10 1751 2327) (Block.part data33_11 0 1099))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_10 1751 2327 (by decide +kernel)) (Block.ok.part holds33_11 0 1099 (by decide +kernel)))

theorem holds32_11 : Block.ok 18 data32_11 :=
  Block.pass (b := (Block.add (Block.part data33_9 2542 1537) (Block.part data33_10 0 1751))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_9 2542 1537 (by decide +kernel)) (Block.ok.part holds33_10 0 1751 (by decide +kernel)))

theorem holds32_10 : Block.ok 18 data32_10 :=
  Block.pass (b := (Block.add (Block.part data33_8 3379 699) (Block.part data33_9 0 2542))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_8 3379 699 (by decide +kernel)) (Block.ok.part holds33_9 0 2542 (by decide +kernel)))

theorem holds32_9 : Block.ok 18 data32_9 :=
  Block.pass (b := (Block.add (Block.part data33_7 4007 72) (Block.part data33_8 0 3379))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_7 4007 72 (by decide +kernel)) (Block.ok.part holds33_8 0 3379 (by decide +kernel)))

theorem holds32_8 : Block.ok 18 data32_8 :=
  Block.pass (b := (Block.part data33_7 500 3507)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_7 500 3507 (by decide +kernel))

theorem holds32_7 : Block.ok 18 data32_7 :=
  Block.pass (b := (Block.add (Block.part data33_6 1107 2971) (Block.part data33_7 0 500))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_6 1107 2971 (by decide +kernel)) (Block.ok.part holds33_7 0 500 (by decide +kernel)))

theorem holds32_6 : Block.ok 18 data32_6 :=
  Block.pass (b := (Block.add (Block.part data33_5 1535 2544) (Block.part data33_6 0 1107))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_5 1535 2544 (by decide +kernel)) (Block.ok.part holds33_6 0 1107 (by decide +kernel)))

theorem holds32_5 : Block.ok 18 data32_5 :=
  Block.pass (b := (Block.add (Block.part data33_4 2006 2072) (Block.part data33_5 0 1535))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_4 2006 2072 (by decide +kernel)) (Block.ok.part holds33_5 0 1535 (by decide +kernel)))

theorem holds32_4 : Block.ok 18 data32_4 :=
  Block.pass (b := (Block.add (Block.part data33_3 2378 1701) (Block.part data33_4 0 2006))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_3 2378 1701 (by decide +kernel)) (Block.ok.part holds33_4 0 2006 (by decide +kernel)))

theorem holds32_3 : Block.ok 18 data32_3 :=
  Block.pass (b := (Block.add (Block.part data33_2 2561 1517) (Block.part data33_3 0 2378))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_2 2561 1517 (by decide +kernel)) (Block.ok.part holds33_3 0 2378 (by decide +kernel)))

theorem holds32_2 : Block.ok 18 data32_2 :=
  Block.pass (b := (Block.add (Block.part data33_1 2998 1081) (Block.part data33_2 0 2561))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_1 2998 1081 (by decide +kernel)) (Block.ok.part holds33_2 0 2561 (by decide +kernel)))

theorem holds32_1 : Block.ok 18 data32_1 :=
  Block.pass (b := (Block.add (Block.part data33_0 3373 705) (Block.part data33_1 0 2998))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_0 3373 705 (by decide +kernel)) (Block.ok.part holds33_1 0 2998 (by decide +kernel)))

theorem holds32_0 : Block.ok 18 data32_0 :=
  Block.pass (b := (Block.part data33_0 0 3373)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_0 0 3373 (by decide +kernel))

theorem holds31_21 : Block.ok 18 data31_21 :=
  Block.pass (b := (Block.part data32_16 610 3469)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_16 610 3469 (by decide +kernel))

theorem holds31_20 : Block.ok 18 data31_20 :=
  Block.pass (b := (Block.add (Block.part data32_15 1128 2951) (Block.part data32_16 0 610))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_15 1128 2951 (by decide +kernel)) (Block.ok.part holds32_16 0 610 (by decide +kernel)))

theorem holds31_19 : Block.ok 18 data31_19 :=
  Block.pass (b := (Block.add (Block.part data32_14 1837 2242) (Block.part data32_15 0 1128))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_14 1837 2242 (by decide +kernel)) (Block.ok.part holds32_15 0 1128 (by decide +kernel)))

theorem holds31_18 : Block.ok 18 data31_18 :=
  Block.pass (b := (Block.add (Block.part data32_13 2637 1442) (Block.part data32_14 0 1837))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_13 2637 1442 (by decide +kernel)) (Block.ok.part holds32_14 0 1837 (by decide +kernel)))

theorem holds31_17 : Block.ok 18 data31_17 :=
  Block.pass (b := (Block.add (Block.part data32_12 3335 744) (Block.part data32_13 0 2637))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_12 3335 744 (by decide +kernel)) (Block.ok.part holds32_13 0 2637 (by decide +kernel)))

theorem holds31_16 : Block.ok 18 data31_16 :=
  Block.pass (b := (Block.part data32_12 118 3217)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_12 118 3217 (by decide +kernel))

theorem holds31_15 : Block.ok 18 data31_15 :=
  Block.pass (b := (Block.add (Block.part data32_11 1075 3004) (Block.part data32_12 0 118))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_11 1075 3004 (by decide +kernel)) (Block.ok.part holds32_12 0 118 (by decide +kernel)))

theorem holds31_14 : Block.ok 18 data31_14 :=
  Block.pass (b := (Block.add (Block.part data32_10 2055 2024) (Block.part data32_11 0 1075))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_10 2055 2024 (by decide +kernel)) (Block.ok.part holds32_11 0 1075 (by decide +kernel)))

theorem holds31_13 : Block.ok 18 data31_13 :=
  Block.pass (b := (Block.add (Block.part data32_9 2981 1098) (Block.part data32_10 0 2055))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_9 2981 1098 (by decide +kernel)) (Block.ok.part holds32_10 0 2055 (by decide +kernel)))

theorem holds31_12 : Block.ok 18 data31_12 :=
  Block.pass (b := (Block.add (Block.part data32_8 3971 107) (Block.part data32_9 0 2981))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_8 3971 107 (by decide +kernel)) (Block.ok.part holds32_9 0 2981 (by decide +kernel)))

theorem holds31_11 : Block.ok 18 data31_11 :=
  Block.pass (b := (Block.part data32_8 919 3052)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_8 919 3052 (by decide +kernel))

theorem holds31_10 : Block.ok 18 data31_10 :=
  Block.pass (b := (Block.add (Block.part data32_7 2014 2065) (Block.part data32_8 0 919))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_7 2014 2065 (by decide +kernel)) (Block.ok.part holds32_8 0 919 (by decide +kernel)))

theorem holds31_9 : Block.ok 18 data31_9 :=
  Block.pass (b := (Block.add (Block.part data32_6 2988 1091) (Block.part data32_7 0 2014))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_6 2988 1091 (by decide +kernel)) (Block.ok.part holds32_7 0 2014 (by decide +kernel)))

theorem holds31_8 : Block.ok 18 data31_8 :=
  Block.pass (b := (Block.add (Block.part data32_5 3910 169) (Block.part data32_6 0 2988))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_5 3910 169 (by decide +kernel)) (Block.ok.part holds32_6 0 2988 (by decide +kernel)))

theorem holds31_7 : Block.ok 18 data31_7 :=
  Block.pass (b := (Block.part data32_5 863 3047)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_5 863 3047 (by decide +kernel))

theorem holds31_6 : Block.ok 18 data31_6 :=
  Block.pass (b := (Block.add (Block.part data32_4 1865 2214) (Block.part data32_5 0 863))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_4 1865 2214 (by decide +kernel)) (Block.ok.part holds32_5 0 863 (by decide +kernel)))

theorem holds31_5 : Block.ok 18 data31_5 :=
  Block.pass (b := (Block.add (Block.part data32_3 2749 1330) (Block.part data32_4 0 1865))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_3 2749 1330 (by decide +kernel)) (Block.ok.part holds32_4 0 1865 (by decide +kernel)))

theorem holds31_4 : Block.ok 18 data31_4 :=
  Block.pass (b := (Block.add (Block.part data32_2 3652 427) (Block.part data32_3 0 2749))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_2 3652 427 (by decide +kernel)) (Block.ok.part holds32_3 0 2749 (by decide +kernel)))

theorem holds31_3 : Block.ok 18 data31_3 :=
  Block.pass (b := (Block.part data32_2 711 2941)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_2 711 2941 (by decide +kernel))
