module

public import PeakReview.Proofs.Edge16S078.Part00069

/-! Terminal root 16. The kernel checks every transition on 166,862 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_32 3535 424) (Block.add data16_33 (Block.part data16_34 0 1300)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 3535 424 (by decide +kernel)) (Block.ok.add holds16_33 (Block.ok.part holds16_34 0 1300 (by decide +kernel))))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_31 1735 2224) (Block.part data16_32 0 3535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 1735 2224 (by decide +kernel)) (Block.ok.part holds16_32 0 3535 (by decide +kernel)))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_29 3933 26) (Block.add data16_30 (Block.part data16_31 0 1735)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 3933 26 (by decide +kernel)) (Block.ok.add holds16_30 (Block.ok.part holds16_31 0 1735 (by decide +kernel))))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_28 2216 1743) (Block.part data16_29 0 3933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 2216 1743 (by decide +kernel)) (Block.ok.part holds16_29 0 3933 (by decide +kernel)))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_27 430 3528) (Block.part data16_28 0 2216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 430 3528 (by decide +kernel)) (Block.ok.part holds16_28 0 2216 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_25 2727 1232) (Block.add data16_26 (Block.part data16_27 0 430)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 2727 1232 (by decide +kernel)) (Block.ok.add holds16_26 (Block.ok.part holds16_27 0 430 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_24 1024 2934) (Block.part data16_25 0 2727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 1024 2934 (by decide +kernel)) (Block.ok.part holds16_25 0 2727 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_22 3335 624) (Block.add data16_23 (Block.part data16_24 0 1024)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 3335 624 (by decide +kernel)) (Block.ok.add holds16_23 (Block.ok.part holds16_24 0 1024 (by decide +kernel))))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_21 1612 2346) (Block.part data16_22 0 3335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 1612 2346 (by decide +kernel)) (Block.ok.part holds16_22 0 3335 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_20 32 3927) (Block.part data16_21 0 1612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 32 3927 (by decide +kernel)) (Block.ok.part holds16_21 0 1612 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 2357 1601) (Block.add data16_19 (Block.part data16_20 0 32)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2357 1601 (by decide +kernel)) (Block.ok.add holds16_19 (Block.ok.part holds16_20 0 32 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 689 3270) (Block.part data16_18 0 2357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 689 3270 (by decide +kernel)) (Block.ok.part holds16_18 0 2357 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 3072 886) (Block.add data16_16 (Block.part data16_17 0 689)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3072 886 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 689 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 1470 2489) (Block.part data16_15 0 3072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1470 2489 (by decide +kernel)) (Block.ok.part holds16_15 0 3072 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 3729 229) (Block.add data16_13 (Block.part data16_14 0 1470)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 3729 229 (by decide +kernel)) (Block.ok.add holds16_13 (Block.ok.part holds16_14 0 1470 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 1936 2023) (Block.part data16_12 0 3729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1936 2023 (by decide +kernel)) (Block.ok.part holds16_12 0 3729 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_10 214 3745) (Block.part data16_11 0 1936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 214 3745 (by decide +kernel)) (Block.ok.part holds16_11 0 1936 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 2413 1546) (Block.add data16_9 (Block.part data16_10 0 214)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2413 1546 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 214 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 686 3273) (Block.part data16_8 0 2413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 686 3273 (by decide +kernel)) (Block.ok.part holds16_8 0 2413 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 2918 1041) (Block.add data16_6 (Block.part data16_7 0 686)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2918 1041 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 686 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1281 2678) (Block.part data16_5 0 2918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1281 2678 (by decide +kernel)) (Block.ok.part holds16_5 0 2918 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3488 471) (Block.add data16_3 (Block.part data16_4 0 1281)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3488 471 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1281 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1787 2172) (Block.part data16_2 0 3488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1787 2172 (by decide +kernel)) (Block.ok.part holds16_2 0 3488 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1787 (by decide +kernel)))

theorem holds14_24 : Block.ok 16 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_34 2316 1674) data15_35)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_34 2316 1674 (by decide +kernel)) holds15_35)

theorem holds14_23 : Block.ok 16 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_33 589 3401) (Block.part data15_34 0 2316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_33 589 3401 (by decide +kernel)) (Block.ok.part holds15_34 0 2316 (by decide +kernel)))

theorem holds14_22 : Block.ok 16 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_31 2861 1129) (Block.add data15_32 (Block.part data15_33 0 589)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_31 2861 1129 (by decide +kernel)) (Block.ok.add holds15_32 (Block.ok.part holds15_33 0 589 (by decide +kernel))))

theorem holds14_21 : Block.ok 16 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_30 992 2999) (Block.part data15_31 0 2861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 992 2999 (by decide +kernel)) (Block.ok.part holds15_31 0 2861 (by decide +kernel)))

theorem holds14_20 : Block.ok 16 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_28 3217 773) (Block.add data15_29 (Block.part data15_30 0 992)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 3217 773 (by decide +kernel)) (Block.ok.add holds15_29 (Block.ok.part holds15_30 0 992 (by decide +kernel))))

theorem holds14_19 : Block.ok 16 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_27 1488 2502) (Block.part data15_28 0 3217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 1488 2502 (by decide +kernel)) (Block.ok.part holds15_28 0 3217 (by decide +kernel)))

theorem holds14_18 : Block.ok 16 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_25 3714 277) (Block.add data15_26 (Block.part data15_27 0 1488)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 3714 277 (by decide +kernel)) (Block.ok.add holds15_26 (Block.ok.part holds15_27 0 1488 (by decide +kernel))))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_24 1926 2064) (Block.part data15_25 0 3714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 1926 2064 (by decide +kernel)) (Block.ok.part holds15_25 0 3714 (by decide +kernel)))

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_23 62 3928) (Block.part data15_24 0 1926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 62 3928 (by decide +kernel)) (Block.ok.part holds15_24 0 1926 (by decide +kernel)))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_21 2311 1679) (Block.add data15_22 (Block.part data15_23 0 62)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 2311 1679 (by decide +kernel)) (Block.ok.add holds15_22 (Block.ok.part holds15_23 0 62 (by decide +kernel))))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_20 674 3317) (Block.part data15_21 0 2311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 674 3317 (by decide +kernel)) (Block.ok.part holds15_21 0 2311 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_18 2978 1012) (Block.add data15_19 (Block.part data15_20 0 674)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 2978 1012 (by decide +kernel)) (Block.ok.add holds15_19 (Block.ok.part holds15_20 0 674 (by decide +kernel))))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_17 1277 2713) (Block.part data15_18 0 2978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 1277 2713 (by decide +kernel)) (Block.ok.part holds15_18 0 2978 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 3628 363) (Block.add data15_16 (Block.part data15_17 0 1277)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 3628 363 (by decide +kernel)) (Block.ok.add holds15_16 (Block.ok.part holds15_17 0 1277 (by decide +kernel))))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_14 1997 1993) (Block.part data15_15 0 3628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 1997 1993 (by decide +kernel)) (Block.ok.part holds15_15 0 3628 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_13 275 3715) (Block.part data15_14 0 1997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 275 3715 (by decide +kernel)) (Block.ok.part holds15_14 0 1997 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 2699 1291) (Block.add data15_12 (Block.part data15_13 0 275)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 2699 1291 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 275 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_10 939 3052) (Block.part data15_11 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 939 3052 (by decide +kernel)) (Block.ok.part holds15_11 0 2699 (by decide +kernel)))
