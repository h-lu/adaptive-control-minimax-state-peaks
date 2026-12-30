module

public import PeakReview.Proofs.Press8.Part00006

/-! Terminal root 8. The kernel checks every transition on 146,291 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds45_22 : Block.ok 8 data45_22 :=
  Block.pass (b := (Block.part data46_16 588 2634)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_16 588 2634 (by decide +kernel))

theorem holds45_21 : Block.ok 8 data45_21 :=
  Block.pass (b := (Block.add (Block.part data46_15 1878 2041) (Block.part data46_16 0 588))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_15 1878 2041 (by decide +kernel)) (Block.ok.part holds46_16 0 588 (by decide +kernel)))

theorem holds45_20 : Block.ok 8 data45_20 :=
  Block.pass (b := (Block.add (Block.part data46_14 2815 1105) (Block.part data46_15 0 1878))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_14 2815 1105 (by decide +kernel)) (Block.ok.part holds46_15 0 1878 (by decide +kernel)))

theorem holds45_19 : Block.ok 8 data45_19 :=
  Block.pass (b := (Block.add (Block.part data46_13 3405 515) (Block.part data46_14 0 2815))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_13 3405 515 (by decide +kernel)) (Block.ok.part holds46_14 0 2815 (by decide +kernel)))

theorem holds45_18 : Block.ok 8 data45_18 :=
  Block.pass (b := (Block.add (Block.part data46_12 3907 12) (Block.part data46_13 0 3405))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_12 3907 12 (by decide +kernel)) (Block.ok.part holds46_13 0 3405 (by decide +kernel)))

theorem holds45_17 : Block.ok 8 data45_17 :=
  Block.pass (b := (Block.part data46_12 629 3278)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_12 629 3278 (by decide +kernel))

theorem holds45_16 : Block.ok 8 data45_16 :=
  Block.pass (b := (Block.add (Block.part data46_11 1381 2539) (Block.part data46_12 0 629))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_11 1381 2539 (by decide +kernel)) (Block.ok.part holds46_12 0 629 (by decide +kernel)))

theorem holds45_15 : Block.ok 8 data45_15 :=
  Block.pass (b := (Block.add (Block.part data46_10 2205 1715) (Block.part data46_11 0 1381))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_10 2205 1715 (by decide +kernel)) (Block.ok.part holds46_11 0 1381 (by decide +kernel)))

theorem holds45_14 : Block.ok 8 data45_14 :=
  Block.pass (b := (Block.add (Block.part data46_9 2946 973) (Block.part data46_10 0 2205))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_9 2946 973 (by decide +kernel)) (Block.ok.part holds46_10 0 2205 (by decide +kernel)))

theorem holds45_13 : Block.ok 8 data45_13 :=
  Block.pass (b := (Block.part data46_9 399 2547)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_9 399 2547 (by decide +kernel))

theorem holds45_12 : Block.ok 8 data45_12 :=
  Block.pass (b := (Block.add (Block.part data46_8 2027 1893) (Block.part data46_9 0 399))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_8 2027 1893 (by decide +kernel)) (Block.ok.part holds46_9 0 399 (by decide +kernel)))

theorem holds45_11 : Block.ok 8 data45_11 :=
  Block.pass (b := (Block.add (Block.part data46_7 3415 505) (Block.part data46_8 0 2027))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_7 3415 505 (by decide +kernel)) (Block.ok.part holds46_8 0 2027 (by decide +kernel)))

theorem holds45_10 : Block.ok 8 data45_10 :=
  Block.pass (b := (Block.part data46_7 804 2611)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_7 804 2611 (by decide +kernel))

theorem holds45_9 : Block.ok 8 data45_9 :=
  Block.pass (b := (Block.add (Block.part data46_6 1820 2099) (Block.part data46_7 0 804))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_6 1820 2099 (by decide +kernel)) (Block.ok.part holds46_7 0 804 (by decide +kernel)))

theorem holds45_8 : Block.ok 8 data45_8 :=
  Block.pass (b := (Block.add (Block.part data46_5 2681 1239) (Block.part data46_6 0 1820))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_5 2681 1239 (by decide +kernel)) (Block.ok.part holds46_6 0 1820 (by decide +kernel)))

theorem holds45_7 : Block.ok 8 data45_7 :=
  Block.pass (b := (Block.part data46_5 150 2531)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_5 150 2531 (by decide +kernel))

theorem holds45_6 : Block.ok 8 data45_6 :=
  Block.pass (b := (Block.add (Block.part data46_4 1462 2458) (Block.part data46_5 0 150))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_4 1462 2458 (by decide +kernel)) (Block.ok.part holds46_5 0 150 (by decide +kernel)))

theorem holds45_5 : Block.ok 8 data45_5 :=
  Block.pass (b := (Block.add (Block.part data46_3 2587 1332) (Block.part data46_4 0 1462))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_3 2587 1332 (by decide +kernel)) (Block.ok.part holds46_4 0 1462 (by decide +kernel)))

theorem holds45_4 : Block.ok 8 data45_4 :=
  Block.pass (b := (Block.add (Block.part data46_2 3816 104) (Block.part data46_3 0 2587))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_2 3816 104 (by decide +kernel)) (Block.ok.part holds46_3 0 2587 (by decide +kernel)))

theorem holds45_3 : Block.ok 8 data45_3 :=
  Block.pass (b := (Block.part data46_2 415 3401)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_2 415 3401 (by decide +kernel))

theorem holds45_2 : Block.ok 8 data45_2 :=
  Block.pass (b := (Block.add (Block.part data46_1 1156 2764) (Block.part data46_2 0 415))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_1 1156 2764 (by decide +kernel)) (Block.ok.part holds46_2 0 415 (by decide +kernel)))

theorem holds45_1 : Block.ok 8 data45_1 :=
  Block.pass (b := (Block.add (Block.part data46_0 2410 1509) (Block.part data46_1 0 1156))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_0 2410 1509 (by decide +kernel)) (Block.ok.part holds46_1 0 1156 (by decide +kernel)))

theorem holds45_0 : Block.ok 8 data45_0 :=
  Block.pass (b := (Block.part data46_0 0 2410)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_0 0 2410 (by decide +kernel))

theorem holds44_39 : Block.ok 8 data44_39 :=
  Block.pass (b := (Block.part data45_30 1834 2218)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_30 1834 2218 (by decide +kernel))

theorem holds44_38 : Block.ok 8 data44_38 :=
  Block.pass (b := (Block.add (Block.part data45_29 3066 986) (Block.part data45_30 0 1834))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_29 3066 986 (by decide +kernel)) (Block.ok.part holds45_30 0 1834 (by decide +kernel)))

theorem holds44_37 : Block.ok 8 data44_37 :=
  Block.pass (b := (Block.part data45_29 341 2725)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_29 341 2725 (by decide +kernel))

theorem holds44_36 : Block.ok 8 data44_36 :=
  Block.pass (b := (Block.add (Block.part data45_28 1490 2562) (Block.part data45_29 0 341))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_28 1490 2562 (by decide +kernel)) (Block.ok.part holds45_29 0 341 (by decide +kernel)))

theorem holds44_35 : Block.ok 8 data44_35 :=
  Block.pass (b := (Block.add (Block.part data45_27 2318 1734) (Block.part data45_28 0 1490))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_27 2318 1734 (by decide +kernel)) (Block.ok.part holds45_28 0 1490 (by decide +kernel)))

theorem holds44_34 : Block.ok 8 data44_34 :=
  Block.pass (b := (Block.add (Block.part data45_26 3064 988) (Block.part data45_27 0 2318))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_26 3064 988 (by decide +kernel)) (Block.ok.part holds45_27 0 2318 (by decide +kernel)))

theorem holds44_33 : Block.ok 8 data44_33 :=
  Block.pass (b := (Block.add (Block.part data45_25 3826 226) (Block.part data45_26 0 3064))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_25 3826 226 (by decide +kernel)) (Block.ok.part holds45_26 0 3064 (by decide +kernel)))

theorem holds44_32 : Block.ok 8 data44_32 :=
  Block.pass (b := (Block.part data45_25 329 3497)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_25 329 3497 (by decide +kernel))

theorem holds44_31 : Block.ok 8 data44_31 :=
  Block.pass (b := (Block.add (Block.part data45_24 979 3073) (Block.part data45_25 0 329))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_24 979 3073 (by decide +kernel)) (Block.ok.part holds45_25 0 329 (by decide +kernel)))

theorem holds44_30 : Block.ok 8 data44_30 :=
  Block.pass (b := (Block.add (Block.part data45_23 1629 2423) (Block.part data45_24 0 979))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_23 1629 2423 (by decide +kernel)) (Block.ok.part holds45_24 0 979 (by decide +kernel)))

theorem holds44_29 : Block.ok 8 data44_29 :=
  Block.pass (b := (Block.add (Block.part data45_22 2684 1368) (Block.part data45_23 0 1629))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_22 2684 1368 (by decide +kernel)) (Block.ok.part holds45_23 0 1629 (by decide +kernel)))

theorem holds44_28 : Block.ok 8 data44_28 :=
  Block.pass (b := (Block.add (Block.part data45_21 3775 277) (Block.part data45_22 0 2684))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds45_21 3775 277 (by decide +kernel)) (Block.ok.part holds45_22 0 2684 (by decide +kernel)))

theorem holds44_27 : Block.ok 8 data44_27 :=
  Block.pass (b := (Block.part data45_21 324 3451)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds45_21 324 3451 (by decide +kernel))
