module

public import PeakReview.Proofs.Edge16S021.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,443 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_31 3618 328) (Block.part data23_32 0 3548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 3618 328 (by decide +kernel)) (Block.ok.part holds23_32 0 3548 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_30 3603 343) (Block.part data23_31 0 3618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 3603 343 (by decide +kernel)) (Block.ok.part holds23_31 0 3618 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_29 3647 299) (Block.part data23_30 0 3603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 3647 299 (by decide +kernel)) (Block.ok.part holds23_30 0 3603 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_28 3514 432) (Block.part data23_29 0 3647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 3514 432 (by decide +kernel)) (Block.ok.part holds23_29 0 3647 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_27 3564 381) (Block.part data23_28 0 3514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 3564 381 (by decide +kernel)) (Block.ok.part holds23_28 0 3514 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_26 3647 299) (Block.part data23_27 0 3564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 3647 299 (by decide +kernel)) (Block.ok.part holds23_27 0 3564 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_25 3668 278) (Block.part data23_26 0 3647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 3668 278 (by decide +kernel)) (Block.ok.part holds23_26 0 3647 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_24 3699 247) (Block.part data23_25 0 3668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 3699 247 (by decide +kernel)) (Block.ok.part holds23_25 0 3668 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_23 3863 83) (Block.part data23_24 0 3699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 3863 83 (by decide +kernel)) (Block.ok.part holds23_24 0 3699 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.part data23_23 61 3802)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_23 61 3802 (by decide +kernel))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_22 228 3717) (Block.part data23_23 0 61))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 228 3717 (by decide +kernel)) (Block.ok.part holds23_23 0 61 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_21 489 3457) (Block.part data23_22 0 228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 489 3457 (by decide +kernel)) (Block.ok.part holds23_22 0 228 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_20 727 3219) (Block.part data23_21 0 489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 727 3219 (by decide +kernel)) (Block.ok.part holds23_21 0 489 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_19 788 3158) (Block.part data23_20 0 727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 788 3158 (by decide +kernel)) (Block.ok.part holds23_20 0 727 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_18 967 2979) (Block.part data23_19 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 967 2979 (by decide +kernel)) (Block.ok.part holds23_19 0 788 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_17 1081 2865) (Block.part data23_18 0 967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 1081 2865 (by decide +kernel)) (Block.ok.part holds23_18 0 967 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_16 1251 2694) (Block.part data23_17 0 1081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 1251 2694 (by decide +kernel)) (Block.ok.part holds23_17 0 1081 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_15 1285 2661) (Block.part data23_16 0 1251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 1285 2661 (by decide +kernel)) (Block.ok.part holds23_16 0 1251 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_14 1268 2678) (Block.part data23_15 0 1285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 1268 2678 (by decide +kernel)) (Block.ok.part holds23_15 0 1285 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_13 1309 2637) (Block.part data23_14 0 1268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 1309 2637 (by decide +kernel)) (Block.ok.part holds23_14 0 1268 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_12 1364 2582) (Block.part data23_13 0 1309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 1364 2582 (by decide +kernel)) (Block.ok.part holds23_13 0 1309 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_11 1485 2460) (Block.part data23_12 0 1364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1485 2460 (by decide +kernel)) (Block.ok.part holds23_12 0 1364 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_10 1827 2119) (Block.part data23_11 0 1485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 1827 2119 (by decide +kernel)) (Block.ok.part holds23_11 0 1485 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 1954 1992) (Block.part data23_10 0 1827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1954 1992 (by decide +kernel)) (Block.ok.part holds23_10 0 1827 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 1991 1955) (Block.part data23_9 0 1954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1991 1955 (by decide +kernel)) (Block.ok.part holds23_9 0 1954 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 2216 1730) (Block.part data23_8 0 1991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2216 1730 (by decide +kernel)) (Block.ok.part holds23_8 0 1991 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 2398 1548) (Block.part data23_7 0 2216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2398 1548 (by decide +kernel)) (Block.ok.part holds23_7 0 2216 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 2714 1231) (Block.part data23_6 0 2398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2714 1231 (by decide +kernel)) (Block.ok.part holds23_6 0 2398 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 2910 1036) (Block.part data23_5 0 2714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 2910 1036 (by decide +kernel)) (Block.ok.part holds23_5 0 2714 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 3153 793) (Block.part data23_4 0 2910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3153 793 (by decide +kernel)) (Block.ok.part holds23_4 0 2910 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 3262 684) (Block.part data23_3 0 3153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3262 684 (by decide +kernel)) (Block.ok.part holds23_3 0 3153 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3441 505) (Block.part data23_2 0 3262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3441 505 (by decide +kernel)) (Block.ok.part holds23_2 0 3262 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3761 184) (Block.part data23_1 0 3441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3761 184 (by decide +kernel)) (Block.ok.part holds23_1 0 3441 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3761)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3761 (by decide +kernel))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.part data22_44 810 3179)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_44 810 3179 (by decide +kernel))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_43 1528 2461) (Block.part data22_44 0 810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 1528 2461 (by decide +kernel)) (Block.ok.part holds22_44 0 810 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_42 1991 1997) (Block.part data22_43 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 1991 1997 (by decide +kernel)) (Block.ok.part holds22_43 0 1528 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_41 2422 1567) (Block.part data22_42 0 1991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 2422 1567 (by decide +kernel)) (Block.ok.part holds22_42 0 1991 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_40 2898 1090) (Block.part data22_41 0 2422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 2898 1090 (by decide +kernel)) (Block.ok.part holds22_41 0 2422 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_39 3414 575) (Block.part data22_40 0 2898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 3414 575 (by decide +kernel)) (Block.ok.part holds22_40 0 2898 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.part data22_39 21 3393)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_39 21 3393 (by decide +kernel))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_38 481 3507) (Block.part data22_39 0 21))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 481 3507 (by decide +kernel)) (Block.ok.part holds22_39 0 21 (by decide +kernel)))
