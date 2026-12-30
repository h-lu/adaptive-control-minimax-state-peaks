module

public import PeakReview.Proofs.Edge16S043.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,076 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S043
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 3668 208) (Block.part data25_2 0 3155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 3668 208 (by decide +kernel)) (Block.ok.part holds25_2 0 3155 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 3788 88) (Block.part data25_1 0 3668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3788 88 (by decide +kernel)) (Block.ok.part holds25_1 0 3668 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 3788)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 3788 (by decide +kernel))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.part data24_17 308 3655)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_17 308 3655 (by decide +kernel))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_16 479 3484) (Block.part data24_17 0 308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 479 3484 (by decide +kernel)) (Block.ok.part holds24_17 0 308 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_15 685 3278) (Block.part data24_16 0 479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 685 3278 (by decide +kernel)) (Block.ok.part holds24_16 0 479 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_14 835 3128) (Block.part data24_15 0 685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 835 3128 (by decide +kernel)) (Block.ok.part holds24_15 0 685 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_13 896 3067) (Block.part data24_14 0 835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 896 3067 (by decide +kernel)) (Block.ok.part holds24_14 0 835 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_12 939 3024) (Block.part data24_13 0 896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 939 3024 (by decide +kernel)) (Block.ok.part holds24_13 0 896 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_11 1365 2598) (Block.part data24_12 0 939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 1365 2598 (by decide +kernel)) (Block.ok.part holds24_12 0 939 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_10 1992 1971) (Block.part data24_11 0 1365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 1992 1971 (by decide +kernel)) (Block.ok.part holds24_11 0 1365 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_9 2805 1157) (Block.part data24_10 0 1992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 2805 1157 (by decide +kernel)) (Block.ok.part holds24_10 0 1992 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_8 3481 482) (Block.part data24_9 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3481 482 (by decide +kernel)) (Block.ok.part holds24_9 0 2805 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.part data24_8 145 3336)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_8 145 3336 (by decide +kernel))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_7 643 3320) (Block.part data24_8 0 145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 643 3320 (by decide +kernel)) (Block.ok.part holds24_8 0 145 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_6 1128 2835) (Block.part data24_7 0 643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1128 2835 (by decide +kernel)) (Block.ok.part holds24_7 0 643 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 1672 2291) (Block.part data24_6 0 1128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1672 2291 (by decide +kernel)) (Block.ok.part holds24_6 0 1128 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 2246 1717) (Block.part data24_5 0 1672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 2246 1717 (by decide +kernel)) (Block.ok.part holds24_5 0 1672 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 2817 1146) (Block.part data24_4 0 2246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2817 1146 (by decide +kernel)) (Block.ok.part holds24_4 0 2246 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 3385 578) (Block.part data24_3 0 2817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 3385 578 (by decide +kernel)) (Block.ok.part holds24_3 0 2817 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3869 94) (Block.part data24_2 0 3385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3869 94 (by decide +kernel)) (Block.ok.part holds24_2 0 3385 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3945 17) (Block.part data24_1 0 3869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3945 17 (by decide +kernel)) (Block.ok.part holds24_1 0 3869 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3945)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3945 (by decide +kernel))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.part data23_19 104 3904)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_19 104 3904 (by decide +kernel))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_18 278 3730) (Block.part data23_19 0 104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 278 3730 (by decide +kernel)) (Block.ok.part holds23_19 0 104 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_17 396 3611) (Block.part data23_18 0 278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 396 3611 (by decide +kernel)) (Block.ok.part holds23_18 0 278 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_16 688 3320) (Block.part data23_17 0 396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 688 3320 (by decide +kernel)) (Block.ok.part holds23_17 0 396 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_15 901 3106) (Block.part data23_16 0 688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 901 3106 (by decide +kernel)) (Block.ok.part holds23_16 0 688 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_14 1170 2838) (Block.part data23_15 0 901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 1170 2838 (by decide +kernel)) (Block.ok.part holds23_15 0 901 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_13 1340 2667) (Block.part data23_14 0 1170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 1340 2667 (by decide +kernel)) (Block.ok.part holds23_14 0 1170 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_12 1678 2330) (Block.part data23_13 0 1340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 1678 2330 (by decide +kernel)) (Block.ok.part holds23_13 0 1340 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_11 1910 2097) (Block.part data23_12 0 1678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1910 2097 (by decide +kernel)) (Block.ok.part holds23_12 0 1678 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_10 2047 1961) (Block.part data23_11 0 1910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2047 1961 (by decide +kernel)) (Block.ok.part holds23_11 0 1910 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_9 2195 1813) (Block.part data23_10 0 2047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 2195 1813 (by decide +kernel)) (Block.ok.part holds23_10 0 2047 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_8 2442 1565) (Block.part data23_9 0 2195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2442 1565 (by decide +kernel)) (Block.ok.part holds23_9 0 2195 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_7 2762 1246) (Block.part data23_8 0 2442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2762 1246 (by decide +kernel)) (Block.ok.part holds23_8 0 2442 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_6 3021 986) (Block.part data23_7 0 2762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 3021 986 (by decide +kernel)) (Block.ok.part holds23_7 0 2762 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 3287 721) (Block.part data23_6 0 3021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 3287 721 (by decide +kernel)) (Block.ok.part holds23_6 0 3021 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 3369 638) (Block.part data23_5 0 3287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3369 638 (by decide +kernel)) (Block.ok.part holds23_5 0 3287 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 3493 515) (Block.part data23_4 0 3369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3493 515 (by decide +kernel)) (Block.ok.part holds23_4 0 3369 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 3684 323) (Block.part data23_3 0 3493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3684 323 (by decide +kernel)) (Block.ok.part holds23_3 0 3493 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 3822 186) (Block.part data23_2 0 3684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 3822 186 (by decide +kernel)) (Block.ok.part holds23_2 0 3684 (by decide +kernel)))
