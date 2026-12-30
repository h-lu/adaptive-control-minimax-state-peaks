module

public import PeakReview.Proofs.Edge16S048.Part00083

/-! Terminal root 16. The kernel checks every transition on 161,908 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 1530 2277) (Block.part data14_12 0 2261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 1530 2277 (by decide +kernel)) (Block.ok.part holds14_12 0 2261 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 653 3153) (Block.part data14_11 0 1530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 653 3153 (by decide +kernel)) (Block.ok.part holds14_11 0 1530 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 3478 329) (Block.add data14_9 (Block.part data14_10 0 653)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 3478 329 (by decide +kernel)) (Block.ok.add holds14_9 (Block.ok.part holds14_10 0 653 (by decide +kernel))))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 2544 1262) (Block.part data14_8 0 3478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 2544 1262 (by decide +kernel)) (Block.ok.part holds14_8 0 3478 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 1624 2182) (Block.part data14_7 0 2544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 1624 2182 (by decide +kernel)) (Block.ok.part holds14_7 0 2544 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 629 3178) (Block.part data14_6 0 1624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 629 3178 (by decide +kernel)) (Block.ok.part holds14_6 0 1624 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3375 431) (Block.add data14_4 (Block.part data14_5 0 629)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3375 431 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 629 (by decide +kernel))))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2282 1525) (Block.part data14_3 0 3375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2282 1525 (by decide +kernel)) (Block.ok.part holds14_3 0 3375 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1080 2726) (Block.part data14_2 0 2282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1080 2726 (by decide +kernel)) (Block.ok.part holds14_2 0 2282 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1080 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.part data13_11 17 4014)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_11 17 4014 (by decide +kernel))

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_10 165 3865) (Block.part data13_11 0 17))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 165 3865 (by decide +kernel)) (Block.ok.part holds13_11 0 17 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_9 359 3671) (Block.part data13_10 0 165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 359 3671 (by decide +kernel)) (Block.ok.part holds13_10 0 165 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_8 536 3495) (Block.part data13_9 0 359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 536 3495 (by decide +kernel)) (Block.ok.part holds13_9 0 359 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 806 3224) (Block.part data13_8 0 536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 806 3224 (by decide +kernel)) (Block.ok.part holds13_8 0 536 (by decide +kernel)))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 1020 3010) (Block.part data13_7 0 806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 1020 3010 (by decide +kernel)) (Block.ok.part holds13_7 0 806 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 1153 2878) (Block.part data13_6 0 1020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 1153 2878 (by decide +kernel)) (Block.ok.part holds13_6 0 1020 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 1239 2791) (Block.part data13_5 0 1153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 1239 2791 (by decide +kernel)) (Block.ok.part holds13_5 0 1153 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1189 2841) (Block.part data13_4 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1189 2841 (by decide +kernel)) (Block.ok.part holds13_4 0 1239 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 872 3159) (Block.part data13_3 0 1189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 872 3159 (by decide +kernel)) (Block.ok.part holds13_3 0 1189 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 447 3583) (Block.part data13_2 0 872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 447 3583 (by decide +kernel)) (Block.ok.part holds13_2 0 872 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 447 (by decide +kernel)))

theorem holds11_11 : Block.ok 16 data11_11 :=
  Block.pass (b := (Block.part data12_11 280 3530)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_11 280 3530 (by decide +kernel))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 479 3331) (Block.part data12_11 0 280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 479 3331 (by decide +kernel)) (Block.ok.part holds12_11 0 280 (by decide +kernel)))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 588 3222) (Block.part data12_10 0 479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 588 3222 (by decide +kernel)) (Block.ok.part holds12_10 0 479 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 744 3066) (Block.part data12_9 0 588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 744 3066 (by decide +kernel)) (Block.ok.part holds12_9 0 588 (by decide +kernel)))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 934 2876) (Block.part data12_8 0 744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 934 2876 (by decide +kernel)) (Block.ok.part holds12_8 0 744 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1026 2783) (Block.part data12_7 0 934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1026 2783 (by decide +kernel)) (Block.ok.part holds12_7 0 934 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 1063 2747) (Block.part data12_6 0 1026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1063 2747 (by decide +kernel)) (Block.ok.part holds12_6 0 1026 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 1002 2808) (Block.part data12_5 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1002 2808 (by decide +kernel)) (Block.ok.part holds12_5 0 1063 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 840 2970) (Block.part data12_4 0 1002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 840 2970 (by decide +kernel)) (Block.ok.part holds12_4 0 1002 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 591 3219) (Block.part data12_3 0 840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 591 3219 (by decide +kernel)) (Block.ok.part holds12_3 0 840 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 259 3551) (Block.part data12_2 0 591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 259 3551 (by decide +kernel)) (Block.ok.part holds12_2 0 591 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 259 (by decide +kernel)))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_10 3476 271) data11_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 3476 271 (by decide +kernel)) holds11_11)

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_9 2906 841) (Block.part data11_10 0 3476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 2906 841 (by decide +kernel)) (Block.ok.part holds11_10 0 3476 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_8 2189 1558) (Block.part data11_9 0 2906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 2189 1558 (by decide +kernel)) (Block.ok.part holds11_9 0 2906 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_7 1369 2378) (Block.part data11_8 0 2189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 1369 2378 (by decide +kernel)) (Block.ok.part holds11_8 0 2189 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_6 554 3193) (Block.part data11_7 0 1369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 554 3193 (by decide +kernel)) (Block.ok.part holds11_7 0 1369 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 3356 391) (Block.add data11_5 (Block.part data11_6 0 554)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3356 391 (by decide +kernel)) (Block.ok.add holds11_5 (Block.ok.part holds11_6 0 554 (by decide +kernel))))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 2530 1217) (Block.part data11_4 0 3356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2530 1217 (by decide +kernel)) (Block.ok.part holds11_4 0 3356 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 1803 1944) (Block.part data11_3 0 2530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1803 1944 (by decide +kernel)) (Block.ok.part holds11_3 0 2530 (by decide +kernel)))
