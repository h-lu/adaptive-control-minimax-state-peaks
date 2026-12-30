module

public import PeakReview.Proofs.Edge20S021.Part00020

/-! Terminal root 20. The kernel checks every transition on 157,255 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 3271 709) (Block.add data15_5 (Block.part data15_6 0 10)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 3271 709 (by decide +kernel)) (Block.ok.add holds15_5 (Block.ok.part holds15_6 0 10 (by decide +kernel))))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 2451 1530) (Block.part data15_4 0 3271))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 2451 1530 (by decide +kernel)) (Block.ok.part holds15_4 0 3271 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1610 2370) (Block.part data15_3 0 2451))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1610 2370 (by decide +kernel)) (Block.ok.part holds15_3 0 2451 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 773 3208) (Block.part data15_2 0 1610))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 773 3208 (by decide +kernel)) (Block.ok.part holds15_2 0 1610 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 773))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 773 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 2681 1031) data14_10)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2681 1031 (by decide +kernel)) holds14_10)

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 1275 2437) (Block.part data14_9 0 2681))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1275 2437 (by decide +kernel)) (Block.ok.part holds14_9 0 2681 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 3557 155) (Block.add data14_7 (Block.part data14_8 0 1275)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 3557 155 (by decide +kernel)) (Block.ok.add holds14_7 (Block.ok.part holds14_8 0 1275 (by decide +kernel))))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 2137 1575) (Block.part data14_6 0 3557))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 2137 1575 (by decide +kernel)) (Block.ok.part holds14_6 0 3557 (by decide +kernel)))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_4 735 2977) (Block.part data14_5 0 2137))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 735 2977 (by decide +kernel)) (Block.ok.part holds14_5 0 2137 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 3018 694) (Block.add data14_3 (Block.part data14_4 0 735)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 3018 694 (by decide +kernel)) (Block.ok.add holds14_3 (Block.ok.part holds14_4 0 735 (by decide +kernel))))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1498 2214) (Block.part data14_2 0 3018))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1498 2214 (by decide +kernel)) (Block.ok.part holds14_2 0 3018 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1498))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1498 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_6 3757 197) data13_7)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 3757 197 (by decide +kernel)) holds13_7)

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 3127 828) (Block.part data13_6 0 3757))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3127 828 (by decide +kernel)) (Block.ok.part holds13_6 0 3757 (by decide +kernel)))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2543 1411) (Block.part data13_5 0 3127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2543 1411 (by decide +kernel)) (Block.ok.part holds13_5 0 3127 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1947 2007) (Block.part data13_4 0 2543))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1947 2007 (by decide +kernel)) (Block.ok.part holds13_4 0 2543 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1415 2540) (Block.part data13_3 0 1947))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1415 2540 (by decide +kernel)) (Block.ok.part holds13_3 0 1947 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 705 3249) (Block.part data13_2 0 1415))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 705 3249 (by decide +kernel)) (Block.ok.part holds13_2 0 1415 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 705))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 705 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.part data12_6 17 3769)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_6 17 3769 (by decide +kernel))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_4 3782 3) (Block.add data12_5 (Block.part data12_6 0 17)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 3782 3 (by decide +kernel)) (Block.ok.add holds12_5 (Block.ok.part holds12_6 0 17 (by decide +kernel))))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_3 3678 108) (Block.part data12_4 0 3782))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 3678 108 (by decide +kernel)) (Block.ok.part holds12_4 0 3782 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_2 3660 125) (Block.part data12_3 0 3678))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 3660 125 (by decide +kernel)) (Block.ok.part holds12_3 0 3678 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_1 3663 123) (Block.part data12_2 0 3660))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 3663 123 (by decide +kernel)) (Block.ok.part holds12_2 0 3660 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 3716 69) (Block.part data12_1 0 3663))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3716 69 (by decide +kernel)) (Block.ok.part holds12_1 0 3663 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 3716)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 3716 (by decide +kernel))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.part data11_6 113 3630)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_6 113 3630 (by decide +kernel))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 383 3360) (Block.part data11_6 0 113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 383 3360 (by decide +kernel)) (Block.ok.part holds11_6 0 113 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 750 2992) (Block.part data11_5 0 383))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 750 2992 (by decide +kernel)) (Block.ok.part holds11_5 0 383 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 1115 2628) (Block.part data11_4 0 750))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 1115 2628 (by decide +kernel)) (Block.ok.part holds11_4 0 750 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 1639 2103) (Block.part data11_3 0 1115))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1639 2103 (by decide +kernel)) (Block.ok.part holds11_3 0 1115 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 2257 1486) (Block.part data11_2 0 1639))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2257 1486 (by decide +kernel)) (Block.ok.part holds11_2 0 1639 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2946 796) (Block.part data11_1 0 2257))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2946 796 (by decide +kernel)) (Block.ok.part holds11_1 0 2257 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2946)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2946 (by decide +kernel))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_6 3309 295) data10_7)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3309 295 (by decide +kernel)) holds10_7)

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_5 3165 438) (Block.part data10_6 0 3309))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3165 438 (by decide +kernel)) (Block.ok.part holds10_6 0 3309 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_4 3169 435) (Block.part data10_5 0 3165))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3169 435 (by decide +kernel)) (Block.ok.part holds10_5 0 3165 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_3 3261 343) (Block.part data10_4 0 3169))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3261 343 (by decide +kernel)) (Block.ok.part holds10_4 0 3169 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_2 3350 253) (Block.part data10_3 0 3261))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3350 253 (by decide +kernel)) (Block.ok.part holds10_3 0 3261 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3387 217) (Block.part data10_2 0 3350))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3387 217 (by decide +kernel)) (Block.ok.part holds10_2 0 3350 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3436 167) (Block.part data10_1 0 3387))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3436 167 (by decide +kernel)) (Block.ok.part holds10_1 0 3387 (by decide +kernel)))
