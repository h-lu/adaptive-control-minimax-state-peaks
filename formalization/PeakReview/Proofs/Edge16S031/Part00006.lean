module

public import PeakReview.Proofs.Edge16S031S000.Part00003
public import PeakReview.Proofs.Edge16S031S001.Part00003
public import PeakReview.Proofs.Edge16S031S002.Part00003
public import PeakReview.Proofs.Edge16S031S003.Part00003
public import PeakReview.Proofs.Edge16S031S004.Part00003
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S031.Data

/-! Terminal root 16. The kernel checks every transition on 168,238 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds25_53 : Block.ok 16 data25_53 :=
  Block.pass (b := (Block.part Edge16S031S004.data0_10 175 3612)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S031S004.holds0_10 175 3612 (by decide +kernel))

theorem holds25_52 : Block.ok 16 data25_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S004.data0_9 193 3594) (Block.part Edge16S031S004.data0_10 0 175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S004.holds0_9 193 3594 (by decide +kernel)) (Block.ok.part Edge16S031S004.holds0_10 0 175 (by decide +kernel)))

theorem holds25_51 : Block.ok 16 data25_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S004.data0_8 219 3568) (Block.part Edge16S031S004.data0_9 0 193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S004.holds0_8 219 3568 (by decide +kernel)) (Block.ok.part Edge16S031S004.holds0_9 0 193 (by decide +kernel)))

theorem holds25_50 : Block.ok 16 data25_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S004.data0_6 3709 78) (Block.add Edge16S031S004.data0_7 (Block.part Edge16S031S004.data0_8 0 219)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S004.holds0_6 3709 78 (by decide +kernel)) (Block.ok.add Edge16S031S004.holds0_7 (Block.ok.part Edge16S031S004.holds0_8 0 219 (by decide +kernel))))

theorem holds25_49 : Block.ok 16 data25_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S004.data0_5 3506 281) (Block.part Edge16S031S004.data0_6 0 3709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S004.holds0_5 3506 281 (by decide +kernel)) (Block.ok.part Edge16S031S004.holds0_6 0 3709 (by decide +kernel)))

theorem holds25_48 : Block.ok 16 data25_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S004.data0_4 3402 385) (Block.part Edge16S031S004.data0_5 0 3506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S004.holds0_4 3402 385 (by decide +kernel)) (Block.ok.part Edge16S031S004.holds0_5 0 3506 (by decide +kernel)))

theorem holds25_47 : Block.ok 16 data25_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S004.data0_3 3279 508) (Block.part Edge16S031S004.data0_4 0 3402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S004.holds0_3 3279 508 (by decide +kernel)) (Block.ok.part Edge16S031S004.holds0_4 0 3402 (by decide +kernel)))

theorem holds25_46 : Block.ok 16 data25_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S004.data0_2 3078 709) (Block.part Edge16S031S004.data0_3 0 3279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S004.holds0_2 3078 709 (by decide +kernel)) (Block.ok.part Edge16S031S004.holds0_3 0 3279 (by decide +kernel)))

theorem holds25_45 : Block.ok 16 data25_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S004.data0_1 2710 1077) (Block.part Edge16S031S004.data0_2 0 3078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S004.holds0_1 2710 1077 (by decide +kernel)) (Block.ok.part Edge16S031S004.holds0_2 0 3078 (by decide +kernel)))

theorem holds25_44 : Block.ok 16 data25_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S004.data0_0 2068 1719) (Block.part Edge16S031S004.data0_1 0 2710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S004.holds0_0 2068 1719 (by decide +kernel)) (Block.ok.part Edge16S031S004.holds0_1 0 2710 (by decide +kernel)))

theorem holds25_43 : Block.ok 16 data25_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S003.data0_10 1775 2012) (Block.part Edge16S031S004.data0_0 0 2068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S003.holds0_10 1775 2012 (by decide +kernel)) (Block.ok.part Edge16S031S004.holds0_0 0 2068 (by decide +kernel)))

theorem holds25_42 : Block.ok 16 data25_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S003.data0_9 1398 2389) (Block.part Edge16S031S003.data0_10 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S003.holds0_9 1398 2389 (by decide +kernel)) (Block.ok.part Edge16S031S003.holds0_10 0 1775 (by decide +kernel)))

theorem holds25_41 : Block.ok 16 data25_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S003.data0_8 1013 2774) (Block.part Edge16S031S003.data0_9 0 1398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S003.holds0_8 1013 2774 (by decide +kernel)) (Block.ok.part Edge16S031S003.holds0_9 0 1398 (by decide +kernel)))

theorem holds25_40 : Block.ok 16 data25_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S003.data0_7 563 3224) (Block.part Edge16S031S003.data0_8 0 1013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S003.holds0_7 563 3224 (by decide +kernel)) (Block.ok.part Edge16S031S003.holds0_8 0 1013 (by decide +kernel)))

theorem holds25_39 : Block.ok 16 data25_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S003.data0_6 127 3660) (Block.part Edge16S031S003.data0_7 0 563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S003.holds0_6 127 3660 (by decide +kernel)) (Block.ok.part Edge16S031S003.holds0_7 0 563 (by decide +kernel)))

theorem holds25_38 : Block.ok 16 data25_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S003.data0_4 3596 191) (Block.add Edge16S031S003.data0_5 (Block.part Edge16S031S003.data0_6 0 127)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S003.holds0_4 3596 191 (by decide +kernel)) (Block.ok.add Edge16S031S003.holds0_5 (Block.ok.part Edge16S031S003.holds0_6 0 127 (by decide +kernel))))

theorem holds25_37 : Block.ok 16 data25_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S003.data0_3 3298 489) (Block.part Edge16S031S003.data0_4 0 3596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S003.holds0_3 3298 489 (by decide +kernel)) (Block.ok.part Edge16S031S003.holds0_4 0 3596 (by decide +kernel)))

theorem holds25_36 : Block.ok 16 data25_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S003.data0_2 3034 753) (Block.part Edge16S031S003.data0_3 0 3298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S003.holds0_2 3034 753 (by decide +kernel)) (Block.ok.part Edge16S031S003.holds0_3 0 3298 (by decide +kernel)))

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S003.data0_1 2852 935) (Block.part Edge16S031S003.data0_2 0 3034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S003.holds0_1 2852 935 (by decide +kernel)) (Block.ok.part Edge16S031S003.holds0_2 0 3034 (by decide +kernel)))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S003.data0_0 2524 1263) (Block.part Edge16S031S003.data0_1 0 2852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S003.holds0_0 2524 1263 (by decide +kernel)) (Block.ok.part Edge16S031S003.holds0_1 0 2852 (by decide +kernel)))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S002.data0_10 2378 1409) (Block.part Edge16S031S003.data0_0 0 2524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S002.holds0_10 2378 1409 (by decide +kernel)) (Block.ok.part Edge16S031S003.holds0_0 0 2524 (by decide +kernel)))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S002.data0_9 1900 1887) (Block.part Edge16S031S002.data0_10 0 2378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S002.holds0_9 1900 1887 (by decide +kernel)) (Block.ok.part Edge16S031S002.holds0_10 0 2378 (by decide +kernel)))

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S002.data0_8 1547 2240) (Block.part Edge16S031S002.data0_9 0 1900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S002.holds0_8 1547 2240 (by decide +kernel)) (Block.ok.part Edge16S031S002.holds0_9 0 1900 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S002.data0_7 1315 2472) (Block.part Edge16S031S002.data0_8 0 1547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S002.holds0_7 1315 2472 (by decide +kernel)) (Block.ok.part Edge16S031S002.holds0_8 0 1547 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S002.data0_6 1121 2666) (Block.part Edge16S031S002.data0_7 0 1315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S002.holds0_6 1121 2666 (by decide +kernel)) (Block.ok.part Edge16S031S002.holds0_7 0 1315 (by decide +kernel)))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S002.data0_5 996 2791) (Block.part Edge16S031S002.data0_6 0 1121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S002.holds0_5 996 2791 (by decide +kernel)) (Block.ok.part Edge16S031S002.holds0_6 0 1121 (by decide +kernel)))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S002.data0_4 835 2952) (Block.part Edge16S031S002.data0_5 0 996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S002.holds0_4 835 2952 (by decide +kernel)) (Block.ok.part Edge16S031S002.holds0_5 0 996 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S002.data0_3 686 3101) (Block.part Edge16S031S002.data0_4 0 835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S002.holds0_3 686 3101 (by decide +kernel)) (Block.ok.part Edge16S031S002.holds0_4 0 835 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S002.data0_2 515 3272) (Block.part Edge16S031S002.data0_3 0 686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S002.holds0_2 515 3272 (by decide +kernel)) (Block.ok.part Edge16S031S002.holds0_3 0 686 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S002.data0_1 303 3484) (Block.part Edge16S031S002.data0_2 0 515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S002.holds0_1 303 3484 (by decide +kernel)) (Block.ok.part Edge16S031S002.holds0_2 0 515 (by decide +kernel)))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S002.data0_0 55 3732) (Block.part Edge16S031S002.data0_1 0 303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S002.holds0_0 55 3732 (by decide +kernel)) (Block.ok.part Edge16S031S002.holds0_1 0 303 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S001.data0_9 3685 102) (Block.add Edge16S031S001.data0_10 (Block.part Edge16S031S002.data0_0 0 55)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S001.holds0_9 3685 102 (by decide +kernel)) (Block.ok.add Edge16S031S001.holds0_10 (Block.ok.part Edge16S031S002.holds0_0 0 55 (by decide +kernel))))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S001.data0_8 3674 113) (Block.part Edge16S031S001.data0_9 0 3685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S001.holds0_8 3674 113 (by decide +kernel)) (Block.ok.part Edge16S031S001.holds0_9 0 3685 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.part Edge16S031S001.data0_8 247 3427)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S031S001.holds0_8 247 3427 (by decide +kernel))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S001.data0_7 404 3383) (Block.part Edge16S031S001.data0_8 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S001.holds0_7 404 3383 (by decide +kernel)) (Block.ok.part Edge16S031S001.holds0_8 0 247 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S001.data0_6 443 3344) (Block.part Edge16S031S001.data0_7 0 404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S001.holds0_6 443 3344 (by decide +kernel)) (Block.ok.part Edge16S031S001.holds0_7 0 404 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S001.data0_5 284 3503) (Block.part Edge16S031S001.data0_6 0 443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S001.holds0_5 284 3503 (by decide +kernel)) (Block.ok.part Edge16S031S001.holds0_6 0 443 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S001.data0_4 414 3373) (Block.part Edge16S031S001.data0_5 0 284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S001.holds0_4 414 3373 (by decide +kernel)) (Block.ok.part Edge16S031S001.holds0_5 0 284 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S001.data0_3 506 3281) (Block.part Edge16S031S001.data0_4 0 414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S001.holds0_3 506 3281 (by decide +kernel)) (Block.ok.part Edge16S031S001.holds0_4 0 414 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S001.data0_2 609 3178) (Block.part Edge16S031S001.data0_3 0 506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S001.holds0_2 609 3178 (by decide +kernel)) (Block.ok.part Edge16S031S001.holds0_3 0 506 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S001.data0_1 619 3168) (Block.part Edge16S031S001.data0_2 0 609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S001.holds0_1 619 3168 (by decide +kernel)) (Block.ok.part Edge16S031S001.holds0_2 0 609 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S031S001.data0_0 850 2937) (Block.part Edge16S031S001.data0_1 0 619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S031S001.holds0_0 850 2937 (by decide +kernel)) (Block.ok.part Edge16S031S001.holds0_1 0 619 (by decide +kernel)))
