module

public import PeakReview.Proofs.Press18.Part00006

/-! Terminal root 18. The kernel checks every transition on 166,710 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press18
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds35_11 : Block.ok 18 data35_11 :=
  Block.pass (b := (Block.add (Block.part data36_10 392 3466) (Block.part data36_11 0 539))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_10 392 3466 (by decide +kernel)) (Block.ok.part holds36_11 0 539 (by decide +kernel)))

theorem holds35_10 : Block.ok 18 data35_10 :=
  Block.pass (b := (Block.add (Block.part data36_9 539 3318) (Block.part data36_10 0 392))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_9 539 3318 (by decide +kernel)) (Block.ok.part holds36_10 0 392 (by decide +kernel)))

theorem holds35_9 : Block.ok 18 data35_9 :=
  Block.pass (b := (Block.add (Block.part data36_8 761 3097) (Block.part data36_9 0 539))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_8 761 3097 (by decide +kernel)) (Block.ok.part holds36_9 0 539 (by decide +kernel)))

theorem holds35_8 : Block.ok 18 data35_8 :=
  Block.pass (b := (Block.add (Block.part data36_7 1017 2840) (Block.part data36_8 0 761))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_7 1017 2840 (by decide +kernel)) (Block.ok.part holds36_8 0 761 (by decide +kernel)))

theorem holds35_7 : Block.ok 18 data35_7 :=
  Block.pass (b := (Block.add (Block.part data36_6 1407 2451) (Block.part data36_7 0 1017))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_6 1407 2451 (by decide +kernel)) (Block.ok.part holds36_7 0 1017 (by decide +kernel)))

theorem holds35_6 : Block.ok 18 data35_6 :=
  Block.pass (b := (Block.add (Block.part data36_5 1865 1993) (Block.part data36_6 0 1407))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_5 1865 1993 (by decide +kernel)) (Block.ok.part holds36_6 0 1407 (by decide +kernel)))

theorem holds35_5 : Block.ok 18 data35_5 :=
  Block.pass (b := (Block.add (Block.part data36_4 2051 1806) (Block.part data36_5 0 1865))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_4 2051 1806 (by decide +kernel)) (Block.ok.part holds36_5 0 1865 (by decide +kernel)))

theorem holds35_4 : Block.ok 18 data35_4 :=
  Block.pass (b := (Block.add (Block.part data36_3 2257 1601) (Block.part data36_4 0 2051))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_3 2257 1601 (by decide +kernel)) (Block.ok.part holds36_4 0 2051 (by decide +kernel)))

theorem holds35_3 : Block.ok 18 data35_3 :=
  Block.pass (b := (Block.add (Block.part data36_2 2360 1497) (Block.part data36_3 0 2257))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_2 2360 1497 (by decide +kernel)) (Block.ok.part holds36_3 0 2257 (by decide +kernel)))

theorem holds35_2 : Block.ok 18 data35_2 :=
  Block.pass (b := (Block.add (Block.part data36_1 2644 1214) (Block.part data36_2 0 2360))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_1 2644 1214 (by decide +kernel)) (Block.ok.part holds36_2 0 2360 (by decide +kernel)))

theorem holds35_1 : Block.ok 18 data35_1 :=
  Block.pass (b := (Block.add (Block.part data36_0 3086 771) (Block.part data36_1 0 2644))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_0 3086 771 (by decide +kernel)) (Block.ok.part holds36_1 0 2644 (by decide +kernel)))

theorem holds35_0 : Block.ok 18 data35_0 :=
  Block.pass (b := (Block.part data36_0 0 3086)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_0 0 3086 (by decide +kernel))

theorem holds34_14 : Block.ok 18 data34_14 :=
  Block.pass (b := (Block.part data35_14 183 3676)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_14 183 3676 (by decide +kernel))

theorem holds34_13 : Block.ok 18 data34_13 :=
  Block.pass (b := (Block.add (Block.part data35_13 152 3707) (Block.part data35_14 0 183))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_13 152 3707 (by decide +kernel)) (Block.ok.part holds35_14 0 183 (by decide +kernel)))

theorem holds34_12 : Block.ok 18 data34_12 :=
  Block.pass (b := (Block.add (Block.part data35_11 3737 122) (Block.add data35_12 (Block.part data35_13 0 152)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_11 3737 122 (by decide +kernel)) (Block.ok.add holds35_12 (Block.ok.part holds35_13 0 152 (by decide +kernel))))

theorem holds34_11 : Block.ok 18 data34_11 :=
  Block.pass (b := (Block.add (Block.part data35_10 3382 477) (Block.part data35_11 0 3737))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_10 3382 477 (by decide +kernel)) (Block.ok.part holds35_11 0 3737 (by decide +kernel)))

theorem holds34_10 : Block.ok 18 data34_10 :=
  Block.pass (b := (Block.add (Block.part data35_9 3372 487) (Block.part data35_10 0 3382))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_9 3372 487 (by decide +kernel)) (Block.ok.part holds35_10 0 3382 (by decide +kernel)))

theorem holds34_9 : Block.ok 18 data34_9 :=
  Block.pass (b := (Block.add (Block.part data35_8 3418 441) (Block.part data35_9 0 3372))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_8 3418 441 (by decide +kernel)) (Block.ok.part holds35_9 0 3372 (by decide +kernel)))

theorem holds34_8 : Block.ok 18 data34_8 :=
  Block.pass (b := (Block.add (Block.part data35_7 3529 329) (Block.part data35_8 0 3418))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_7 3529 329 (by decide +kernel)) (Block.ok.part holds35_8 0 3418 (by decide +kernel)))

theorem holds34_7 : Block.ok 18 data34_7 :=
  Block.pass (b := (Block.part data35_7 21 3508)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_7 21 3508 (by decide +kernel))

theorem holds34_6 : Block.ok 18 data34_6 :=
  Block.pass (b := (Block.add (Block.part data35_6 245 3614) (Block.part data35_7 0 21))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_6 245 3614 (by decide +kernel)) (Block.ok.part holds35_7 0 21 (by decide +kernel)))

theorem holds34_5 : Block.ok 18 data34_5 :=
  Block.pass (b := (Block.add (Block.part data35_5 228 3631) (Block.part data35_6 0 245))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_5 228 3631 (by decide +kernel)) (Block.ok.part holds35_6 0 245 (by decide +kernel)))

theorem holds34_4 : Block.ok 18 data34_4 :=
  Block.pass (b := (Block.add (Block.part data35_4 218 3641) (Block.part data35_5 0 228))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_4 218 3641 (by decide +kernel)) (Block.ok.part holds35_5 0 228 (by decide +kernel)))

theorem holds34_3 : Block.ok 18 data34_3 :=
  Block.pass (b := (Block.add (Block.part data35_3 15 3844) (Block.part data35_4 0 218))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_3 15 3844 (by decide +kernel)) (Block.ok.part holds35_4 0 218 (by decide +kernel)))

theorem holds34_2 : Block.ok 18 data34_2 :=
  Block.pass (b := (Block.add (Block.part data35_1 3832 27) (Block.add data35_2 (Block.part data35_3 0 15)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_1 3832 27 (by decide +kernel)) (Block.ok.add holds35_2 (Block.ok.part holds35_3 0 15 (by decide +kernel))))

theorem holds34_1 : Block.ok 18 data34_1 :=
  Block.pass (b := (Block.add (Block.part data35_0 3725 133) (Block.part data35_1 0 3832))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_0 3725 133 (by decide +kernel)) (Block.ok.part holds35_1 0 3832 (by decide +kernel)))

theorem holds34_0 : Block.ok 18 data34_0 :=
  Block.pass (b := (Block.part data35_0 0 3725)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_0 0 3725 (by decide +kernel))

theorem holds33_14 : Block.ok 18 data33_14 :=
  Block.pass (b := (Block.add (Block.part data34_13 3797 151) data34_14)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_13 3797 151 (by decide +kernel)) holds34_14)

theorem holds33_13 : Block.ok 18 data33_13 :=
  Block.pass (b := (Block.add (Block.part data34_12 3486 463) (Block.part data34_13 0 3797))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_12 3486 463 (by decide +kernel)) (Block.ok.part holds34_13 0 3797 (by decide +kernel)))

theorem holds33_12 : Block.ok 18 data33_12 :=
  Block.pass (b := (Block.add (Block.part data34_11 3310 638) (Block.part data34_12 0 3486))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_11 3310 638 (by decide +kernel)) (Block.ok.part holds34_12 0 3486 (by decide +kernel)))

theorem holds33_11 : Block.ok 18 data33_11 :=
  Block.pass (b := (Block.add (Block.part data34_10 3049 899) (Block.part data34_11 0 3310))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_10 3049 899 (by decide +kernel)) (Block.ok.part holds34_11 0 3310 (by decide +kernel)))

theorem holds33_10 : Block.ok 18 data33_10 :=
  Block.pass (b := (Block.add (Block.part data34_9 3191 758) (Block.part data34_10 0 3049))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_9 3191 758 (by decide +kernel)) (Block.ok.part holds34_10 0 3049 (by decide +kernel)))

theorem holds33_9 : Block.ok 18 data33_9 :=
  Block.pass (b := (Block.add (Block.part data34_8 3453 495) (Block.part data34_9 0 3191))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_8 3453 495 (by decide +kernel)) (Block.ok.part holds34_9 0 3191 (by decide +kernel)))

theorem holds33_8 : Block.ok 18 data33_8 :=
  Block.pass (b := (Block.add (Block.part data34_7 3638 311) (Block.part data34_8 0 3453))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_7 3638 311 (by decide +kernel)) (Block.ok.part holds34_8 0 3453 (by decide +kernel)))

theorem holds33_7 : Block.ok 18 data33_7 :=
  Block.pass (b := (Block.add (Block.part data34_6 3900 48) (Block.part data34_7 0 3638))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_6 3900 48 (by decide +kernel)) (Block.ok.part holds34_7 0 3638 (by decide +kernel)))

theorem holds33_6 : Block.ok 18 data33_6 :=
  Block.pass (b := (Block.part data34_6 42 3858)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_6 42 3858 (by decide +kernel))

theorem holds33_5 : Block.ok 18 data33_5 :=
  Block.pass (b := (Block.add (Block.part data34_5 26 3922) (Block.part data34_6 0 42))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_5 26 3922 (by decide +kernel)) (Block.ok.part holds34_6 0 42 (by decide +kernel)))

theorem holds33_4 : Block.ok 18 data33_4 :=
  Block.pass (b := (Block.add (Block.part data34_3 3812 136) (Block.add data34_4 (Block.part data34_5 0 26)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_3 3812 136 (by decide +kernel)) (Block.ok.add holds34_4 (Block.ok.part holds34_5 0 26 (by decide +kernel))))

theorem holds33_3 : Block.ok 18 data33_3 :=
  Block.pass (b := (Block.add (Block.part data34_2 3833 116) (Block.part data34_3 0 3812))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_2 3833 116 (by decide +kernel)) (Block.ok.part holds34_3 0 3812 (by decide +kernel)))

theorem holds33_2 : Block.ok 18 data33_2 :=
  Block.pass (b := (Block.add (Block.part data34_1 3772 176) (Block.part data34_2 0 3833))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_1 3772 176 (by decide +kernel)) (Block.ok.part holds34_2 0 3833 (by decide +kernel)))

theorem holds33_1 : Block.ok 18 data33_1 :=
  Block.pass (b := (Block.add (Block.part data34_0 3720 228) (Block.part data34_1 0 3772))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_0 3720 228 (by decide +kernel)) (Block.ok.part holds34_1 0 3772 (by decide +kernel)))

theorem holds33_0 : Block.ok 18 data33_0 :=
  Block.pass (b := (Block.part data34_0 0 3720)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_0 0 3720 (by decide +kernel))
