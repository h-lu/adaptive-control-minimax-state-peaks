module

public import PeakReview.Proofs.Edge20S018.Part00006

/-! Terminal root 20. The kernel checks every transition on 160,305 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 548 3330) (Block.part data18_9 0 300))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 548 3330 (by decide +kernel)) (Block.ok.part holds18_9 0 300 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 753 3126) (Block.part data18_8 0 548))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 753 3126 (by decide +kernel)) (Block.ok.part holds18_8 0 548 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 803 3076) (Block.part data18_7 0 753))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 803 3076 (by decide +kernel)) (Block.ok.part holds18_7 0 753 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 543 3336) (Block.part data18_6 0 803))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 543 3336 (by decide +kernel)) (Block.ok.part holds18_6 0 803 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 282 3596) (Block.part data18_5 0 543))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 282 3596 (by decide +kernel)) (Block.ok.part holds18_5 0 543 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 231 3648) (Block.part data18_4 0 282))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 231 3648 (by decide +kernel)) (Block.ok.part holds18_4 0 282 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 244 3635) (Block.part data18_3 0 231))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 244 3635 (by decide +kernel)) (Block.ok.part holds18_3 0 231 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 193 3686) (Block.part data18_2 0 244))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 193 3686 (by decide +kernel)) (Block.ok.part holds18_2 0 244 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 193))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 193 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_10 3875 99) data17_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 3875 99 (by decide +kernel)) holds17_11)

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_9 3718 256) (Block.part data17_10 0 3875))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3718 256 (by decide +kernel)) (Block.ok.part holds17_10 0 3875 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_8 3668 306) (Block.part data17_9 0 3718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3668 306 (by decide +kernel)) (Block.ok.part holds17_9 0 3718 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 3661 313) (Block.part data17_8 0 3668))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3661 313 (by decide +kernel)) (Block.ok.part holds17_8 0 3668 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 3646 328) (Block.part data17_7 0 3661))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3646 328 (by decide +kernel)) (Block.ok.part holds17_7 0 3661 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 3552 422) (Block.part data17_6 0 3646))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3552 422 (by decide +kernel)) (Block.ok.part holds17_6 0 3646 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 3449 525) (Block.part data17_5 0 3552))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3449 525 (by decide +kernel)) (Block.ok.part holds17_5 0 3552 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 3446 528) (Block.part data17_4 0 3449))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3446 528 (by decide +kernel)) (Block.ok.part holds17_4 0 3449 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 3368 606) (Block.part data17_3 0 3446))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3368 606 (by decide +kernel)) (Block.ok.part holds17_3 0 3446 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3489 485) (Block.part data17_2 0 3368))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3489 485 (by decide +kernel)) (Block.ok.part holds17_2 0 3368 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3747 226) (Block.part data17_1 0 3489))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3747 226 (by decide +kernel)) (Block.ok.part holds17_1 0 3489 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3747)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3747 (by decide +kernel))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_10 3053 668) data16_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 3053 668 (by decide +kernel)) holds16_11)

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_9 2470 1251) (Block.part data16_10 0 3053))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 2470 1251 (by decide +kernel)) (Block.ok.part holds16_10 0 3053 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 1893 1828) (Block.part data16_9 0 2470))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1893 1828 (by decide +kernel)) (Block.ok.part holds16_9 0 2470 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 1180 2541) (Block.part data16_8 0 1893))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1180 2541 (by decide +kernel)) (Block.ok.part holds16_8 0 1893 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 300 3420) (Block.part data16_7 0 1180))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 300 3420 (by decide +kernel)) (Block.ok.part holds16_7 0 1180 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 3140 581) (Block.add data16_5 (Block.part data16_6 0 300)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 3140 581 (by decide +kernel)) (Block.ok.add holds16_5 (Block.ok.part holds16_6 0 300 (by decide +kernel))))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 2293 1428) (Block.part data16_4 0 3140))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 2293 1428 (by decide +kernel)) (Block.ok.part holds16_4 0 3140 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1462 2259) (Block.part data16_3 0 2293))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1462 2259 (by decide +kernel)) (Block.ok.part holds16_3 0 2293 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 714 3007) (Block.part data16_2 0 1462))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 714 3007 (by decide +kernel)) (Block.ok.part holds16_2 0 1462 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 714))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 714 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 3138 619) data15_9)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 3138 619 (by decide +kernel)) holds15_9)

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 2480 1277) (Block.part data15_8 0 3138))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 2480 1277 (by decide +kernel)) (Block.ok.part holds15_8 0 3138 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 1573 2184) (Block.part data15_7 0 2480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 1573 2184 (by decide +kernel)) (Block.ok.part holds15_7 0 2480 (by decide +kernel)))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 489 3268) (Block.part data15_6 0 1573))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 489 3268 (by decide +kernel)) (Block.ok.part holds15_6 0 1573 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 3121 636) (Block.add data15_4 (Block.part data15_5 0 489)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 3121 636 (by decide +kernel)) (Block.ok.add holds15_4 (Block.ok.part holds15_5 0 489 (by decide +kernel))))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1982 1775) (Block.part data15_3 0 3121))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1982 1775 (by decide +kernel)) (Block.ok.part holds15_3 0 3121 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 929 2828) (Block.part data15_2 0 1982))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 929 2828 (by decide +kernel)) (Block.ok.part holds15_2 0 1982 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 929))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 929 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_6 3691 180) data14_7)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 3691 180 (by decide +kernel)) holds14_7)

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 3460 411) (Block.part data14_6 0 3691))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 3460 411 (by decide +kernel)) (Block.ok.part holds14_6 0 3691 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 2980 891) (Block.part data14_5 0 3460))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 2980 891 (by decide +kernel)) (Block.ok.part holds14_5 0 3460 (by decide +kernel)))
