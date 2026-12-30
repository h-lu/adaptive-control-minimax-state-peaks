module

public import PeakReview.Proofs.Edge16S101S013.Part00034

/-! Terminal root 16. The kernel checks every transition on 164,869 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_21 3357 602) (Block.add data6_22 (Block.part data6_23 0 30)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 3357 602 (by decide +kernel)) (Block.ok.add holds6_22 (Block.ok.part holds6_23 0 30 (by decide +kernel))))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_20 2789 1170) (Block.part data6_21 0 3357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 2789 1170 (by decide +kernel)) (Block.ok.part holds6_21 0 3357 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_19 2190 1768) (Block.part data6_20 0 2789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 2190 1768 (by decide +kernel)) (Block.ok.part holds6_20 0 2789 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_18 1538 2421) (Block.part data6_19 0 2190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 1538 2421 (by decide +kernel)) (Block.ok.part holds6_19 0 2190 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 1013 2946) (Block.part data6_18 0 1538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1013 2946 (by decide +kernel)) (Block.ok.part holds6_18 0 1538 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 334 3625) (Block.part data6_17 0 1013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 334 3625 (by decide +kernel)) (Block.ok.part holds6_17 0 1013 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_14 3551 408) (Block.add data6_15 (Block.part data6_16 0 334)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 3551 408 (by decide +kernel)) (Block.ok.add holds6_15 (Block.ok.part holds6_16 0 334 (by decide +kernel))))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 2866 1093) (Block.part data6_14 0 3551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 2866 1093 (by decide +kernel)) (Block.ok.part holds6_14 0 3551 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 2350 1609) (Block.part data6_13 0 2866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2350 1609 (by decide +kernel)) (Block.ok.part holds6_13 0 2866 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 1699 2260) (Block.part data6_12 0 2350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1699 2260 (by decide +kernel)) (Block.ok.part holds6_12 0 2350 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 1039 2920) (Block.part data6_11 0 1699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1039 2920 (by decide +kernel)) (Block.ok.part holds6_11 0 1699 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 421 3537) (Block.part data6_10 0 1039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 421 3537 (by decide +kernel)) (Block.ok.part holds6_10 0 1039 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 3818 141) (Block.add data6_8 (Block.part data6_9 0 421)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 3818 141 (by decide +kernel)) (Block.ok.add holds6_8 (Block.ok.part holds6_9 0 421 (by decide +kernel))))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 3229 730) (Block.part data6_7 0 3818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 3229 730 (by decide +kernel)) (Block.ok.part holds6_7 0 3818 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 2805 1154) (Block.part data6_6 0 3229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2805 1154 (by decide +kernel)) (Block.ok.part holds6_6 0 3229 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 2328 1631) (Block.part data6_5 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2328 1631 (by decide +kernel)) (Block.ok.part holds6_5 0 2805 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 1776 2183) (Block.part data6_4 0 2328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1776 2183 (by decide +kernel)) (Block.ok.part holds6_4 0 2328 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1198 2761) (Block.part data6_3 0 1776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1198 2761 (by decide +kernel)) (Block.ok.part holds6_3 0 1776 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 626 3333) (Block.part data6_2 0 1198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 626 3333 (by decide +kernel)) (Block.ok.part holds6_2 0 1198 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 626 (by decide +kernel)))

theorem holds4_25 : Block.ok 16 data4_25 :=
  Block.pass (b := (Block.add (Block.part data5_31 2636 1329) data5_32)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_31 2636 1329 (by decide +kernel)) holds5_32)

theorem holds4_24 : Block.ok 16 data4_24 :=
  Block.pass (b := (Block.add (Block.part data5_30 1318 2646) (Block.part data5_31 0 2636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_30 1318 2646 (by decide +kernel)) (Block.ok.part holds5_31 0 2636 (by decide +kernel)))

theorem holds4_23 : Block.ok 16 data4_23 :=
  Block.pass (b := (Block.add (Block.part data5_28 3834 130) (Block.add data5_29 (Block.part data5_30 0 1318)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_28 3834 130 (by decide +kernel)) (Block.ok.add holds5_29 (Block.ok.part holds5_30 0 1318 (by decide +kernel))))

theorem holds4_22 : Block.ok 16 data4_22 :=
  Block.pass (b := (Block.add (Block.part data5_27 2481 1484) (Block.part data5_28 0 3834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_27 2481 1484 (by decide +kernel)) (Block.ok.part holds5_28 0 3834 (by decide +kernel)))

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_26 1357 2608) (Block.part data5_27 0 2481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_26 1357 2608 (by decide +kernel)) (Block.ok.part holds5_27 0 2481 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_25 153 3811) (Block.part data5_26 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_25 153 3811 (by decide +kernel)) (Block.ok.part holds5_26 0 1357 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_23 2892 1072) (Block.add data5_24 (Block.part data5_25 0 153)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 2892 1072 (by decide +kernel)) (Block.ok.add holds5_24 (Block.ok.part holds5_25 0 153 (by decide +kernel))))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_22 1681 2284) (Block.part data5_23 0 2892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 1681 2284 (by decide +kernel)) (Block.ok.part holds5_23 0 2892 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_21 783 3181) (Block.part data5_22 0 1681))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 783 3181 (by decide +kernel)) (Block.ok.part holds5_22 0 1681 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_19 3649 316) (Block.add data5_20 (Block.part data5_21 0 783)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 3649 316 (by decide +kernel)) (Block.ok.add holds5_20 (Block.ok.part holds5_21 0 783 (by decide +kernel))))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_18 2720 1244) (Block.part data5_19 0 3649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 2720 1244 (by decide +kernel)) (Block.ok.part holds5_19 0 3649 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_17 1639 2326) (Block.part data5_18 0 2720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 1639 2326 (by decide +kernel)) (Block.ok.part holds5_18 0 2720 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_16 643 3321) (Block.part data5_17 0 1639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 643 3321 (by decide +kernel)) (Block.ok.part holds5_17 0 1639 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 3526 438) (Block.add data5_15 (Block.part data5_16 0 643)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 3526 438 (by decide +kernel)) (Block.ok.add holds5_15 (Block.ok.part holds5_16 0 643 (by decide +kernel))))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 2537 1428) (Block.part data5_14 0 3526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 2537 1428 (by decide +kernel)) (Block.ok.part holds5_14 0 3526 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 1504 2461) (Block.part data5_13 0 2537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 1504 2461 (by decide +kernel)) (Block.ok.part holds5_13 0 2537 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 490 3474) (Block.part data5_12 0 1504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 490 3474 (by decide +kernel)) (Block.ok.part holds5_12 0 1504 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 3459 505) (Block.add data5_10 (Block.part data5_11 0 490)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3459 505 (by decide +kernel)) (Block.ok.add holds5_10 (Block.ok.part holds5_11 0 490 (by decide +kernel))))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 2463 1502) (Block.part data5_9 0 3459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2463 1502 (by decide +kernel)) (Block.ok.part holds5_9 0 3459 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 1525 2439) (Block.part data5_8 0 2463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1525 2439 (by decide +kernel)) (Block.ok.part holds5_8 0 2463 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 455 3510) (Block.part data5_7 0 1525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 455 3510 (by decide +kernel)) (Block.ok.part holds5_7 0 1525 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 3515 449) (Block.add data5_5 (Block.part data5_6 0 455)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3515 449 (by decide +kernel)) (Block.ok.add holds5_5 (Block.ok.part holds5_6 0 455 (by decide +kernel))))
