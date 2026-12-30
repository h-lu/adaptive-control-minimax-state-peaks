module

public import PeakReview.Proofs.Edge20S003.Part00041

/-! Terminal root 20. The kernel checks every transition on 166,931 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_16 316 3565) (Block.part data14_17 0 1290))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 316 3565 (by decide +kernel)) (Block.ok.part holds14_17 0 1290 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_14 3329 552) (Block.add data14_15 (Block.part data14_16 0 316)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 3329 552 (by decide +kernel)) (Block.ok.add holds14_15 (Block.ok.part holds14_16 0 316 (by decide +kernel))))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 2303 1578) (Block.part data14_14 0 3329))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 2303 1578 (by decide +kernel)) (Block.ok.part holds14_14 0 3329 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 1352 2529) (Block.part data14_13 0 2303))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 1352 2529 (by decide +kernel)) (Block.ok.part holds14_13 0 2303 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 458 3423) (Block.part data14_12 0 1352))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 458 3423 (by decide +kernel)) (Block.ok.part holds14_12 0 1352 (by decide +kernel)))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 3488 393) (Block.add data14_10 (Block.part data14_11 0 458)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 3488 393 (by decide +kernel)) (Block.ok.add holds14_10 (Block.ok.part holds14_11 0 458 (by decide +kernel))))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 2544 1336) (Block.part data14_9 0 3488))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 2544 1336 (by decide +kernel)) (Block.ok.part holds14_9 0 3488 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 1642 2239) (Block.part data14_8 0 2544))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 1642 2239 (by decide +kernel)) (Block.ok.part holds14_8 0 2544 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 633 3248) (Block.part data14_7 0 1642))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 633 3248 (by decide +kernel)) (Block.ok.part holds14_7 0 1642 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3563 318) (Block.add data14_5 (Block.part data14_6 0 633)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3563 318 (by decide +kernel)) (Block.ok.add holds14_5 (Block.ok.part holds14_6 0 633 (by decide +kernel))))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2664 1217) (Block.part data14_4 0 3563))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2664 1217 (by decide +kernel)) (Block.ok.part holds14_4 0 3563 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1767 2114) (Block.part data14_3 0 2664))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1767 2114 (by decide +kernel)) (Block.ok.part holds14_3 0 2664 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 893 2988) (Block.part data14_2 0 1767))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 893 2988 (by decide +kernel)) (Block.ok.part holds14_2 0 1767 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 893))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 893 (by decide +kernel)))

theorem holds12_17 : Block.ok 20 data12_17 :=
  Block.pass (b := (Block.add (Block.part data13_19 3299 713) data13_20)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_19 3299 713 (by decide +kernel)) holds13_20)

theorem holds12_16 : Block.ok 20 data12_16 :=
  Block.pass (b := (Block.add (Block.part data13_18 2522 1490) (Block.part data13_19 0 3299))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_18 2522 1490 (by decide +kernel)) (Block.ok.part holds13_19 0 3299 (by decide +kernel)))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_17 1868 2144) (Block.part data13_18 0 2522))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 1868 2144 (by decide +kernel)) (Block.ok.part holds13_18 0 2522 (by decide +kernel)))

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_16 1190 2823) (Block.part data13_17 0 1868))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 1190 2823 (by decide +kernel)) (Block.ok.part holds13_17 0 1868 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_15 596 3416) (Block.part data13_16 0 1190))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 596 3416 (by decide +kernel)) (Block.ok.part holds13_16 0 1190 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_13 4010 2) (Block.add data13_14 (Block.part data13_15 0 596)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 4010 2 (by decide +kernel)) (Block.ok.add holds13_14 (Block.ok.part holds13_15 0 596 (by decide +kernel))))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_12 3382 631) (Block.part data13_13 0 4010))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 3382 631 (by decide +kernel)) (Block.ok.part holds13_13 0 4010 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_11 2780 1232) (Block.part data13_12 0 3382))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 2780 1232 (by decide +kernel)) (Block.ok.part holds13_12 0 3382 (by decide +kernel)))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 2114 1898) (Block.part data13_11 0 2780))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 2114 1898 (by decide +kernel)) (Block.ok.part holds13_11 0 2780 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 1519 2493) (Block.part data13_10 0 2114))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 1519 2493 (by decide +kernel)) (Block.ok.part holds13_10 0 2114 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 916 3097) (Block.part data13_9 0 1519))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 916 3097 (by decide +kernel)) (Block.ok.part holds13_9 0 1519 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 177 3835) (Block.part data13_8 0 916))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 177 3835 (by decide +kernel)) (Block.ok.part holds13_8 0 916 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 3581 431) (Block.add data13_6 (Block.part data13_7 0 177)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3581 431 (by decide +kernel)) (Block.ok.add holds13_6 (Block.ok.part holds13_7 0 177 (by decide +kernel))))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 2734 1279) (Block.part data13_5 0 3581))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 2734 1279 (by decide +kernel)) (Block.ok.part holds13_5 0 3581 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 1980 2032) (Block.part data13_4 0 2734))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 1980 2032 (by decide +kernel)) (Block.ok.part holds13_4 0 2734 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1327 2685) (Block.part data13_3 0 1980))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1327 2685 (by decide +kernel)) (Block.ok.part holds13_3 0 1980 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 598 3414) (Block.part data13_2 0 1327))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 598 3414 (by decide +kernel)) (Block.ok.part holds13_2 0 1327 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 598))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 598 (by decide +kernel)))

theorem holds11_17 : Block.ok 20 data11_17 :=
  Block.pass (b := (Block.add (Block.part data12_16 3944 88) data12_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_16 3944 88 (by decide +kernel)) holds12_17)

theorem holds11_16 : Block.ok 20 data11_16 :=
  Block.pass (b := (Block.add (Block.part data12_15 3683 348) (Block.part data12_16 0 3944))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 3683 348 (by decide +kernel)) (Block.ok.part holds12_16 0 3944 (by decide +kernel)))

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_14 3694 338) (Block.part data12_15 0 3683))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 3694 338 (by decide +kernel)) (Block.ok.part holds12_15 0 3683 (by decide +kernel)))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_13 3591 440) (Block.part data12_14 0 3694))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 3591 440 (by decide +kernel)) (Block.ok.part holds12_14 0 3694 (by decide +kernel)))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_12 3415 617) (Block.part data12_13 0 3591))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 3415 617 (by decide +kernel)) (Block.ok.part holds12_13 0 3591 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_11 3312 719) (Block.part data12_12 0 3415))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 3312 719 (by decide +kernel)) (Block.ok.part holds12_12 0 3415 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_10 3195 837) (Block.part data12_11 0 3312))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 3195 837 (by decide +kernel)) (Block.ok.part holds12_11 0 3312 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_9 3220 811) (Block.part data12_10 0 3195))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 3220 811 (by decide +kernel)) (Block.ok.part holds12_10 0 3195 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_8 3187 845) (Block.part data12_9 0 3220))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 3187 845 (by decide +kernel)) (Block.ok.part holds12_9 0 3220 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_7 3282 750) (Block.part data12_8 0 3187))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 3282 750 (by decide +kernel)) (Block.ok.part holds12_8 0 3187 (by decide +kernel)))
