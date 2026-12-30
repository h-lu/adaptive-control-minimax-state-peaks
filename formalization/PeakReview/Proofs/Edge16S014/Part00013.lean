module

public import PeakReview.Proofs.Edge16S014.Part00006

/-! Terminal root 16. The kernel checks every transition on 157,185 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 3441 422) (Block.part data18_7 0 3499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3441 422 (by decide +kernel)) (Block.ok.part holds18_7 0 3499 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 3499 365) (Block.part data18_6 0 3441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3499 365 (by decide +kernel)) (Block.ok.part holds18_6 0 3441 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 3489 375) (Block.part data18_5 0 3499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3489 375 (by decide +kernel)) (Block.ok.part holds18_5 0 3499 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 3409 454) (Block.part data18_4 0 3489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3409 454 (by decide +kernel)) (Block.ok.part holds18_4 0 3489 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 3470 394) (Block.part data18_3 0 3409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3470 394 (by decide +kernel)) (Block.ok.part holds18_3 0 3409 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 3505 359) (Block.part data18_2 0 3470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 3505 359 (by decide +kernel)) (Block.ok.part holds18_2 0 3470 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3738 125) (Block.part data18_1 0 3505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3738 125 (by decide +kernel)) (Block.ok.part holds18_1 0 3505 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3738)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3738 (by decide +kernel))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 3204 471) data17_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3204 471 (by decide +kernel)) holds17_8)

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 2971 704) (Block.part data17_7 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2971 704 (by decide +kernel)) (Block.ok.part holds17_7 0 3204 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 2897 778) (Block.part data17_6 0 2971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2897 778 (by decide +kernel)) (Block.ok.part holds17_6 0 2971 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 2754 921) (Block.part data17_5 0 2897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2754 921 (by decide +kernel)) (Block.ok.part holds17_5 0 2897 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 2737 938) (Block.part data17_4 0 2754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2737 938 (by decide +kernel)) (Block.ok.part holds17_4 0 2754 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 2912 763) (Block.part data17_3 0 2737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2912 763 (by decide +kernel)) (Block.ok.part holds17_3 0 2737 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 2960 715) (Block.part data17_2 0 2912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 2960 715 (by decide +kernel)) (Block.ok.part holds17_2 0 2912 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3171 504) (Block.part data17_1 0 2960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3171 504 (by decide +kernel)) (Block.ok.part holds17_1 0 2960 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3171)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3171 (by decide +kernel))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 2731 926) data16_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 2731 926 (by decide +kernel)) holds16_8)

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 2076 1582) (Block.part data16_7 0 2731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2076 1582 (by decide +kernel)) (Block.ok.part holds16_7 0 2731 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 1344 2313) (Block.part data16_6 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1344 2313 (by decide +kernel)) (Block.ok.part holds16_6 0 2076 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 759 2899) (Block.part data16_5 0 1344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 759 2899 (by decide +kernel)) (Block.ok.part holds16_5 0 1344 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 348 3309) (Block.part data16_4 0 759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 348 3309 (by decide +kernel)) (Block.ok.part holds16_4 0 759 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 121 3537) (Block.part data16_3 0 348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 121 3537 (by decide +kernel)) (Block.ok.part holds16_3 0 348 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 21 3636) (Block.part data16_2 0 121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 21 3636 (by decide +kernel)) (Block.ok.part holds16_2 0 121 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 21))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 21 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_6 2685 882) data15_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2685 882 (by decide +kernel)) holds15_7)

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 2001 1567) (Block.part data15_6 0 2685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2001 1567 (by decide +kernel)) (Block.ok.part holds15_6 0 2685 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 1338 2229) (Block.part data15_5 0 2001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1338 2229 (by decide +kernel)) (Block.ok.part holds15_5 0 2001 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 827 2740) (Block.part data15_4 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 827 2740 (by decide +kernel)) (Block.ok.part holds15_4 0 1338 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 374 3194) (Block.part data15_3 0 827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 374 3194 (by decide +kernel)) (Block.ok.part holds15_3 0 827 (by decide +kernel)))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 96 3471) (Block.part data15_2 0 374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 96 3471 (by decide +kernel)) (Block.ok.part holds15_2 0 374 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 96))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 96 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_5 2854 788) data14_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 2854 788 (by decide +kernel)) holds14_6)

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 2038 1604) (Block.part data14_5 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 2038 1604 (by decide +kernel)) (Block.ok.part holds14_5 0 2854 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 1392 2250) (Block.part data14_4 0 2038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 1392 2250 (by decide +kernel)) (Block.ok.part holds14_4 0 2038 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 812 2830) (Block.part data14_3 0 1392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 812 2830 (by decide +kernel)) (Block.ok.part holds14_3 0 1392 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 392 3250) (Block.part data14_2 0 812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 392 3250 (by decide +kernel)) (Block.ok.part holds14_2 0 812 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 392 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2663 790) data13_5)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2663 790 (by decide +kernel)) holds13_5)

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1914 1539) (Block.part data13_4 0 2663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1914 1539 (by decide +kernel)) (Block.ok.part holds13_4 0 2663 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1130 2323) (Block.part data13_3 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1130 2323 (by decide +kernel)) (Block.ok.part holds13_3 0 1914 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 519 2934) (Block.part data13_2 0 1130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 519 2934 (by decide +kernel)) (Block.ok.part holds13_2 0 1130 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 519 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.part data12_4 53 3306)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_4 53 3306 (by decide +kernel))
