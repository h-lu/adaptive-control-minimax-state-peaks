module

public import PeakReview.Proofs.Edge16S108.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,590 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S108
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 3561 374) (Block.part data25_6 0 3891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 3561 374 (by decide +kernel)) (Block.ok.part holds25_6 0 3891 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_4 3151 785) (Block.part data25_5 0 3561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 3151 785 (by decide +kernel)) (Block.ok.part holds25_5 0 3561 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 2405 1530) (Block.part data25_4 0 3151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2405 1530 (by decide +kernel)) (Block.ok.part holds25_4 0 3151 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 1594 2342) (Block.part data25_3 0 2405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 1594 2342 (by decide +kernel)) (Block.ok.part holds25_3 0 2405 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 833 3102) (Block.part data25_2 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 833 3102 (by decide +kernel)) (Block.ok.part holds25_2 0 1594 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 833 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.part data24_21 1400 2557)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_21 1400 2557 (by decide +kernel))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_20 2533 1423) (Block.part data24_21 0 1400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 2533 1423 (by decide +kernel)) (Block.ok.part holds24_21 0 1400 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_19 3340 617) (Block.part data24_20 0 2533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 3340 617 (by decide +kernel)) (Block.ok.part holds24_20 0 2533 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_18 3871 85) (Block.part data24_19 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 3871 85 (by decide +kernel)) (Block.ok.part holds24_19 0 3340 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.part data24_18 908 2963)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_18 908 2963 (by decide +kernel))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_17 1548 2409) (Block.part data24_18 0 908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 1548 2409 (by decide +kernel)) (Block.ok.part holds24_18 0 908 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_16 1800 2156) (Block.part data24_17 0 1548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 1800 2156 (by decide +kernel)) (Block.ok.part holds24_17 0 1548 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_15 1838 2119) (Block.part data24_16 0 1800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 1838 2119 (by decide +kernel)) (Block.ok.part holds24_16 0 1800 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_14 1745 2211) (Block.part data24_15 0 1838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 1745 2211 (by decide +kernel)) (Block.ok.part holds24_15 0 1838 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_13 1816 2141) (Block.part data24_14 0 1745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 1816 2141 (by decide +kernel)) (Block.ok.part holds24_14 0 1745 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_12 2199 1757) (Block.part data24_13 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 2199 1757 (by decide +kernel)) (Block.ok.part holds24_13 0 1816 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_11 2574 1383) (Block.part data24_12 0 2199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 2574 1383 (by decide +kernel)) (Block.ok.part holds24_12 0 2199 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_10 2852 1104) (Block.part data24_11 0 2574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 2852 1104 (by decide +kernel)) (Block.ok.part holds24_11 0 2574 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_9 3150 807) (Block.part data24_10 0 2852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 3150 807 (by decide +kernel)) (Block.ok.part holds24_10 0 2852 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_8 3427 529) (Block.part data24_9 0 3150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3427 529 (by decide +kernel)) (Block.ok.part holds24_9 0 3150 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_7 3731 226) (Block.part data24_8 0 3427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 3731 226 (by decide +kernel)) (Block.ok.part holds24_8 0 3427 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_6 3738 218) (Block.part data24_7 0 3731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 3738 218 (by decide +kernel)) (Block.ok.part holds24_7 0 3731 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 3903 54) (Block.part data24_6 0 3738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 3903 54 (by decide +kernel)) (Block.ok.part holds24_6 0 3738 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.part data24_5 209 3694)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_5 209 3694 (by decide +kernel))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 507 3449) (Block.part data24_5 0 209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 507 3449 (by decide +kernel)) (Block.ok.part holds24_5 0 209 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 474 3483) (Block.part data24_4 0 507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 474 3483 (by decide +kernel)) (Block.ok.part holds24_4 0 507 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 436 3520) (Block.part data24_3 0 474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 436 3520 (by decide +kernel)) (Block.ok.part holds24_3 0 474 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 123 3834) (Block.part data24_2 0 436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 123 3834 (by decide +kernel)) (Block.ok.part holds24_2 0 436 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 123 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.part data23_23 2001 1992)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_23 2001 1992 (by decide +kernel))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_22 3478 515) (Block.part data23_23 0 2001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 3478 515 (by decide +kernel)) (Block.ok.part holds23_23 0 2001 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.part data23_22 918 2560)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_22 918 2560 (by decide +kernel))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_21 2292 1700) (Block.part data23_22 0 918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 2292 1700 (by decide +kernel)) (Block.ok.part holds23_22 0 918 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_20 3584 409) (Block.part data23_21 0 2292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 3584 409 (by decide +kernel)) (Block.ok.part holds23_21 0 2292 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.part data23_20 827 2757)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_20 827 2757 (by decide +kernel))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_19 2196 1796) (Block.part data23_20 0 827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2196 1796 (by decide +kernel)) (Block.ok.part holds23_20 0 827 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_18 3885 108) (Block.part data23_19 0 2196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 3885 108 (by decide +kernel)) (Block.ok.part holds23_19 0 2196 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.part data23_18 1321 2564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_18 1321 2564 (by decide +kernel))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_17 2240 1752) (Block.part data23_18 0 1321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 2240 1752 (by decide +kernel)) (Block.ok.part holds23_18 0 1321 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_16 3198 795) (Block.part data23_17 0 2240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 3198 795 (by decide +kernel)) (Block.ok.part holds23_17 0 2240 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_15 3987 5) (Block.part data23_16 0 3198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 3987 5 (by decide +kernel)) (Block.ok.part holds23_16 0 3198 (by decide +kernel)))
