module

public import PeakReview.Proofs.Edge20S010.Part00006

/-! Terminal root 20. The kernel checks every transition on 166,470 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_6 : Block.ok 20 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_3 3531 383) (Block.part data24_4 0 2357))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 3531 383 (by decide +kernel)) (Block.ok.part holds24_4 0 2357 (by decide +kernel)))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.part data24_3 308 3223)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_3 308 3223 (by decide +kernel))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 1228 2687) (Block.part data24_3 0 308))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1228 2687 (by decide +kernel)) (Block.ok.part holds24_3 0 308 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 2152 1762) (Block.part data24_2 0 1228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2152 1762 (by decide +kernel)) (Block.ok.part holds24_2 0 1228 (by decide +kernel)))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_0 3421 493) (Block.part data24_1 0 2152))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3421 493 (by decide +kernel)) (Block.ok.part holds24_1 0 2152 (by decide +kernel)))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.part data24_0 1327 2094)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 1327 2094 (by decide +kernel))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1327)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1327 (by decide +kernel))

theorem holds22_21 : Block.ok 20 data22_21 :=
  Block.pass (b := (Block.part data23_16 155 3790)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_16 155 3790 (by decide +kernel))

theorem holds22_20 : Block.ok 20 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_15 737 3208) (Block.part data23_16 0 155))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 737 3208 (by decide +kernel)) (Block.ok.part holds23_16 0 155 (by decide +kernel)))

theorem holds22_19 : Block.ok 20 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_14 1463 2482) (Block.part data23_15 0 737))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 1463 2482 (by decide +kernel)) (Block.ok.part holds23_15 0 737 (by decide +kernel)))

theorem holds22_18 : Block.ok 20 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_13 2040 1905) (Block.part data23_14 0 1463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 2040 1905 (by decide +kernel)) (Block.ok.part holds23_14 0 1463 (by decide +kernel)))

theorem holds22_17 : Block.ok 20 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_12 2678 1267) (Block.part data23_13 0 2040))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2678 1267 (by decide +kernel)) (Block.ok.part holds23_13 0 2040 (by decide +kernel)))

theorem holds22_16 : Block.ok 20 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_11 3323 622) (Block.part data23_12 0 2678))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 3323 622 (by decide +kernel)) (Block.ok.part holds23_12 0 2678 (by decide +kernel)))

theorem holds22_15 : Block.ok 20 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_10 3848 97) (Block.part data23_11 0 3323))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 3848 97 (by decide +kernel)) (Block.ok.part holds23_11 0 3323 (by decide +kernel)))

theorem holds22_14 : Block.ok 20 data22_14 :=
  Block.pass (b := (Block.part data23_10 498 3350)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_10 498 3350 (by decide +kernel))

theorem holds22_13 : Block.ok 20 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_9 1153 2792) (Block.part data23_10 0 498))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1153 2792 (by decide +kernel)) (Block.ok.part holds23_10 0 498 (by decide +kernel)))

theorem holds22_12 : Block.ok 20 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_8 1878 2067) (Block.part data23_9 0 1153))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1878 2067 (by decide +kernel)) (Block.ok.part holds23_9 0 1153 (by decide +kernel)))

theorem holds22_11 : Block.ok 20 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_7 2718 1227) (Block.part data23_8 0 1878))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2718 1227 (by decide +kernel)) (Block.ok.part holds23_8 0 1878 (by decide +kernel)))

theorem holds22_10 : Block.ok 20 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_6 3612 333) (Block.part data23_7 0 2718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 3612 333 (by decide +kernel)) (Block.ok.part holds23_7 0 2718 (by decide +kernel)))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.part data23_6 958 2654)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_6 958 2654 (by decide +kernel))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_5 2178 1767) (Block.part data23_6 0 958))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2178 1767 (by decide +kernel)) (Block.ok.part holds23_6 0 958 (by decide +kernel)))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_4 3090 855) (Block.part data23_5 0 2178))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3090 855 (by decide +kernel)) (Block.ok.part holds23_5 0 2178 (by decide +kernel)))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.part data23_4 76 3014)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 76 3014 (by decide +kernel))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 555 3390) (Block.part data23_4 0 76))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 555 3390 (by decide +kernel)) (Block.ok.part holds23_4 0 76 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 1202 2743) (Block.part data23_3 0 555))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1202 2743 (by decide +kernel)) (Block.ok.part holds23_3 0 555 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 2414 1531) (Block.part data23_2 0 1202))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2414 1531 (by decide +kernel)) (Block.ok.part holds23_2 0 1202 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_0 3901 44) (Block.part data23_1 0 2414))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3901 44 (by decide +kernel)) (Block.ok.part holds23_1 0 2414 (by decide +kernel)))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.part data23_0 1778 2123)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 1778 2123 (by decide +kernel))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1778)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1778 (by decide +kernel))

theorem holds21_25 : Block.ok 20 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_20 3747 190) data22_21)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3747 190 (by decide +kernel)) holds22_21)

theorem holds21_24 : Block.ok 20 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_19 3873 64) (Block.part data22_20 0 3747))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 3873 64 (by decide +kernel)) (Block.ok.part holds22_20 0 3747 (by decide +kernel)))

theorem holds21_23 : Block.ok 20 data21_23 :=
  Block.pass (b := (Block.part data22_19 206 3667)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_19 206 3667 (by decide +kernel))

theorem holds21_22 : Block.ok 20 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_18 277 3660) (Block.part data22_19 0 206))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 277 3660 (by decide +kernel)) (Block.ok.part holds22_19 0 206 (by decide +kernel)))

theorem holds21_21 : Block.ok 20 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_17 535 3402) (Block.part data22_18 0 277))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 535 3402 (by decide +kernel)) (Block.ok.part holds22_18 0 277 (by decide +kernel)))

theorem holds21_20 : Block.ok 20 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_16 851 3087) (Block.part data22_17 0 535))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 851 3087 (by decide +kernel)) (Block.ok.part holds22_17 0 535 (by decide +kernel)))

theorem holds21_19 : Block.ok 20 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_15 1233 2704) (Block.part data22_16 0 851))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1233 2704 (by decide +kernel)) (Block.ok.part holds22_16 0 851 (by decide +kernel)))

theorem holds21_18 : Block.ok 20 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_14 1482 2455) (Block.part data22_15 0 1233))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1482 2455 (by decide +kernel)) (Block.ok.part holds22_15 0 1233 (by decide +kernel)))

theorem holds21_17 : Block.ok 20 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_13 1919 2018) (Block.part data22_14 0 1482))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 1919 2018 (by decide +kernel)) (Block.ok.part holds22_14 0 1482 (by decide +kernel)))

theorem holds21_16 : Block.ok 20 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_12 2156 1781) (Block.part data22_13 0 1919))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2156 1781 (by decide +kernel)) (Block.ok.part holds22_13 0 1919 (by decide +kernel)))

theorem holds21_15 : Block.ok 20 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_11 2548 1389) (Block.part data22_12 0 2156))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2548 1389 (by decide +kernel)) (Block.ok.part holds22_12 0 2156 (by decide +kernel)))

theorem holds21_14 : Block.ok 20 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_10 3087 851) (Block.part data22_11 0 2548))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3087 851 (by decide +kernel)) (Block.ok.part holds22_11 0 2548 (by decide +kernel)))

theorem holds21_13 : Block.ok 20 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_9 3730 207) (Block.part data22_10 0 3087))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 3730 207 (by decide +kernel)) (Block.ok.part holds22_10 0 3087 (by decide +kernel)))
