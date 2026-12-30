module

public import PeakReview.Proofs.Edge20S017.Part00076

/-! Terminal root 20. The kernel checks every transition on 163,775 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_5 1014 2926) (Block.part data13_6 0 2180))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 1014 2926 (by decide +kernel)) (Block.ok.part holds13_6 0 2180 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 3718 221) (Block.add data13_4 (Block.part data13_5 0 1014)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 3718 221 (by decide +kernel)) (Block.ok.add holds13_4 (Block.ok.part holds13_5 0 1014 (by decide +kernel))))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 2505 1434) (Block.part data13_3 0 3718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2505 1434 (by decide +kernel)) (Block.ok.part holds13_3 0 3718 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1337 2602) (Block.part data13_2 0 2505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1337 2602 (by decide +kernel)) (Block.ok.part holds13_2 0 2505 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1337))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1337 (by decide +kernel)))

theorem holds11_17 : Block.ok 20 data11_17 :=
  Block.pass (b := (Block.add (Block.part data12_19 3616 226) data12_20)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_19 3616 226 (by decide +kernel)) holds12_20)

theorem holds11_16 : Block.ok 20 data11_16 :=
  Block.pass (b := (Block.add (Block.part data12_18 3294 548) (Block.part data12_19 0 3616))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_18 3294 548 (by decide +kernel)) (Block.ok.part holds12_19 0 3616 (by decide +kernel)))

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_17 2647 1194) (Block.part data12_18 0 3294))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_17 2647 1194 (by decide +kernel)) (Block.ok.part holds12_18 0 3294 (by decide +kernel)))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_16 2184 1658) (Block.part data12_17 0 2647))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_16 2184 1658 (by decide +kernel)) (Block.ok.part holds12_17 0 2647 (by decide +kernel)))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_15 1814 2028) (Block.part data12_16 0 2184))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 1814 2028 (by decide +kernel)) (Block.ok.part holds12_16 0 2184 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_14 1417 2424) (Block.part data12_15 0 1814))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 1417 2424 (by decide +kernel)) (Block.ok.part holds12_15 0 1814 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_13 987 2855) (Block.part data12_14 0 1417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 987 2855 (by decide +kernel)) (Block.ok.part holds12_14 0 1417 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_12 495 3347) (Block.part data12_13 0 987))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 495 3347 (by decide +kernel)) (Block.ok.part holds12_13 0 987 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_10 3671 170) (Block.add data12_11 (Block.part data12_12 0 495)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 3671 170 (by decide +kernel)) (Block.ok.add holds12_11 (Block.ok.part holds12_12 0 495 (by decide +kernel))))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_9 3103 739) (Block.part data12_10 0 3671))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 3103 739 (by decide +kernel)) (Block.ok.part holds12_10 0 3671 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_8 2510 1332) (Block.part data12_9 0 3103))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 2510 1332 (by decide +kernel)) (Block.ok.part holds12_9 0 3103 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_7 1913 1928) (Block.part data12_8 0 2510))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1913 1928 (by decide +kernel)) (Block.ok.part holds12_8 0 2510 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_6 1054 2788) (Block.part data12_7 0 1913))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1054 2788 (by decide +kernel)) (Block.ok.part holds12_7 0 1913 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_5 82 3760) (Block.part data12_6 0 1054))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 82 3760 (by decide +kernel)) (Block.ok.part holds12_6 0 1054 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 2975 866) (Block.add data12_4 (Block.part data12_5 0 82)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2975 866 (by decide +kernel)) (Block.ok.add holds12_4 (Block.ok.part holds12_5 0 82 (by decide +kernel))))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 1973 1869) (Block.part data12_3 0 2975))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1973 1869 (by decide +kernel)) (Block.ok.part holds12_3 0 2975 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 985 2857) (Block.part data12_2 0 1973))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 985 2857 (by decide +kernel)) (Block.ok.part holds12_2 0 1973 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 985))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 985 (by decide +kernel)))

theorem holds10_17 : Block.ok 20 data10_17 :=
  Block.pass (b := (Block.part data11_17 179 3801)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_17 179 3801 (by decide +kernel))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.add (Block.part data11_16 208 3771) (Block.part data11_17 0 179))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_16 208 3771 (by decide +kernel)) (Block.ok.part holds11_17 0 179 (by decide +kernel)))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_15 298 3681) (Block.part data11_16 0 208))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_15 298 3681 (by decide +kernel)) (Block.ok.part holds11_16 0 208 (by decide +kernel)))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_14 463 3516) (Block.part data11_15 0 298))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 463 3516 (by decide +kernel)) (Block.ok.part holds11_15 0 298 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_13 491 3488) (Block.part data11_14 0 463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 491 3488 (by decide +kernel)) (Block.ok.part holds11_14 0 463 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_12 485 3494) (Block.part data11_13 0 491))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 485 3494 (by decide +kernel)) (Block.ok.part holds11_13 0 491 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_11 394 3585) (Block.part data11_12 0 485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 394 3585 (by decide +kernel)) (Block.ok.part holds11_12 0 485 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_10 342 3637) (Block.part data11_11 0 394))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 342 3637 (by decide +kernel)) (Block.ok.part holds11_11 0 394 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_9 296 3683) (Block.part data11_10 0 342))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 296 3683 (by decide +kernel)) (Block.ok.part holds11_10 0 342 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_8 355 3625) (Block.part data11_9 0 296))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 355 3625 (by decide +kernel)) (Block.ok.part holds11_9 0 296 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_7 405 3574) (Block.part data11_8 0 355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 405 3574 (by decide +kernel)) (Block.ok.part holds11_8 0 355 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_6 425 3554) (Block.part data11_7 0 405))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 425 3554 (by decide +kernel)) (Block.ok.part holds11_7 0 405 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_5 521 3458) (Block.part data11_6 0 425))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 521 3458 (by decide +kernel)) (Block.ok.part holds11_6 0 425 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 551 3428) (Block.part data11_5 0 521))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 551 3428 (by decide +kernel)) (Block.ok.part holds11_5 0 521 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 478 3501) (Block.part data11_4 0 551))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 478 3501 (by decide +kernel)) (Block.ok.part holds11_4 0 551 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 324 3655) (Block.part data11_3 0 478))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 324 3655 (by decide +kernel)) (Block.ok.part holds11_3 0 478 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 149 3830) (Block.part data11_2 0 324))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 149 3830 (by decide +kernel)) (Block.ok.part holds11_2 0 324 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 149))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 149 (by decide +kernel)))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_16 3494 343) data10_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_16 3494 343 (by decide +kernel)) holds10_17)
