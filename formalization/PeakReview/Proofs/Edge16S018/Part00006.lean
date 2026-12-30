module

public import PeakReview.Proofs.Edge16S018S000.Part00002
public import PeakReview.Proofs.Edge16S018S001.Part00003
public import PeakReview.Proofs.Edge16S018S002.Part00003
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S018.Data

/-! Terminal root 16. The kernel checks every transition on 168,704 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds25_42 : Block.ok 16 data25_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S002.data0_9 3767 26) Edge16S018S002.data0_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S002.holds0_9 3767 26 (by decide +kernel)) Edge16S018S002.holds0_10)

theorem holds25_41 : Block.ok 16 data25_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S002.data0_8 3566 227) (Block.part Edge16S018S002.data0_9 0 3767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S002.holds0_8 3566 227 (by decide +kernel)) (Block.ok.part Edge16S018S002.holds0_9 0 3767 (by decide +kernel)))

theorem holds25_40 : Block.ok 16 data25_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S002.data0_7 3744 49) (Block.part Edge16S018S002.data0_8 0 3566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S002.holds0_7 3744 49 (by decide +kernel)) (Block.ok.part Edge16S018S002.holds0_8 0 3566 (by decide +kernel)))

theorem holds25_39 : Block.ok 16 data25_39 :=
  Block.pass (b := (Block.part Edge16S018S002.data0_7 502 3242)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S018S002.holds0_7 502 3242 (by decide +kernel))

theorem holds25_38 : Block.ok 16 data25_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S002.data0_6 1319 2474) (Block.part Edge16S018S002.data0_7 0 502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S002.holds0_6 1319 2474 (by decide +kernel)) (Block.ok.part Edge16S018S002.holds0_7 0 502 (by decide +kernel)))

theorem holds25_37 : Block.ok 16 data25_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S002.data0_5 2077 1715) (Block.part Edge16S018S002.data0_6 0 1319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S002.holds0_5 2077 1715 (by decide +kernel)) (Block.ok.part Edge16S018S002.holds0_6 0 1319 (by decide +kernel)))

theorem holds25_36 : Block.ok 16 data25_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S002.data0_4 2803 990) (Block.part Edge16S018S002.data0_5 0 2077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S002.holds0_4 2803 990 (by decide +kernel)) (Block.ok.part Edge16S018S002.holds0_5 0 2077 (by decide +kernel)))

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S002.data0_3 3690 103) (Block.part Edge16S018S002.data0_4 0 2803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S002.holds0_3 3690 103 (by decide +kernel)) (Block.ok.part Edge16S018S002.holds0_4 0 2803 (by decide +kernel)))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.part Edge16S018S002.data0_3 608 3082)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S018S002.holds0_3 608 3082 (by decide +kernel))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S002.data0_2 1404 2389) (Block.part Edge16S018S002.data0_3 0 608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S002.holds0_2 1404 2389 (by decide +kernel)) (Block.ok.part Edge16S018S002.holds0_3 0 608 (by decide +kernel)))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S002.data0_1 2332 1461) (Block.part Edge16S018S002.data0_2 0 1404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S002.holds0_1 2332 1461 (by decide +kernel)) (Block.ok.part Edge16S018S002.holds0_2 0 1404 (by decide +kernel)))

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S002.data0_0 2998 794) (Block.part Edge16S018S002.data0_1 0 2332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S002.holds0_0 2998 794 (by decide +kernel)) (Block.ok.part Edge16S018S002.holds0_1 0 2332 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S001.data0_10 3547 246) (Block.part Edge16S018S002.data0_0 0 2998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S001.holds0_10 3547 246 (by decide +kernel)) (Block.ok.part Edge16S018S002.holds0_0 0 2998 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.part Edge16S018S001.data0_10 160 3387)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S018S001.holds0_10 160 3387 (by decide +kernel))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S001.data0_9 579 3214) (Block.part Edge16S018S001.data0_10 0 160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S001.holds0_9 579 3214 (by decide +kernel)) (Block.ok.part Edge16S018S001.holds0_10 0 160 (by decide +kernel)))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S001.data0_8 1168 2625) (Block.part Edge16S018S001.data0_9 0 579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S001.holds0_8 1168 2625 (by decide +kernel)) (Block.ok.part Edge16S018S001.holds0_9 0 579 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S001.data0_7 1772 2021) (Block.part Edge16S018S001.data0_8 0 1168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S001.holds0_7 1772 2021 (by decide +kernel)) (Block.ok.part Edge16S018S001.holds0_8 0 1168 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S001.data0_6 2361 1432) (Block.part Edge16S018S001.data0_7 0 1772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S001.holds0_6 2361 1432 (by decide +kernel)) (Block.ok.part Edge16S018S001.holds0_7 0 1772 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S001.data0_5 2693 1099) (Block.part Edge16S018S001.data0_6 0 2361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S001.holds0_5 2693 1099 (by decide +kernel)) (Block.ok.part Edge16S018S001.holds0_6 0 2361 (by decide +kernel)))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S001.data0_4 3209 584) (Block.part Edge16S018S001.data0_5 0 2693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S001.holds0_4 3209 584 (by decide +kernel)) (Block.ok.part Edge16S018S001.holds0_5 0 2693 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S001.data0_3 3757 36) (Block.part Edge16S018S001.data0_4 0 3209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S001.holds0_3 3757 36 (by decide +kernel)) (Block.ok.part Edge16S018S001.holds0_4 0 3209 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.part Edge16S018S001.data0_3 919 2838)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S018S001.holds0_3 919 2838 (by decide +kernel))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S001.data0_2 1998 1795) (Block.part Edge16S018S001.data0_3 0 919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S001.holds0_2 1998 1795 (by decide +kernel)) (Block.ok.part Edge16S018S001.holds0_3 0 919 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S001.data0_1 3113 680) (Block.part Edge16S018S001.data0_2 0 1998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S001.holds0_1 3113 680 (by decide +kernel)) (Block.ok.part Edge16S018S001.holds0_2 0 1998 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.part Edge16S018S001.data0_1 190 2923)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S018S001.holds0_1 190 2923 (by decide +kernel))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S001.data0_0 979 2813) (Block.part Edge16S018S001.data0_1 0 190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S001.holds0_0 979 2813 (by decide +kernel)) (Block.ok.part Edge16S018S001.holds0_1 0 190 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S000.data0_10 1935 1858) (Block.part Edge16S018S001.data0_0 0 979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S000.holds0_10 1935 1858 (by decide +kernel)) (Block.ok.part Edge16S018S001.holds0_0 0 979 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S000.data0_9 3145 648) (Block.part Edge16S018S000.data0_10 0 1935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S000.holds0_9 3145 648 (by decide +kernel)) (Block.ok.part Edge16S018S000.holds0_10 0 1935 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.part Edge16S018S000.data0_9 786 2359)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S018S000.holds0_9 786 2359 (by decide +kernel))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S000.data0_8 2157 1636) (Block.part Edge16S018S000.data0_9 0 786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S000.holds0_8 2157 1636 (by decide +kernel)) (Block.ok.part Edge16S018S000.holds0_9 0 786 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S000.data0_7 3199 594) (Block.part Edge16S018S000.data0_8 0 2157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S000.holds0_7 3199 594 (by decide +kernel)) (Block.ok.part Edge16S018S000.holds0_8 0 2157 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.part Edge16S018S000.data0_7 471 2728)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S018S000.holds0_7 471 2728 (by decide +kernel))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S000.data0_6 1460 2333) (Block.part Edge16S018S000.data0_7 0 471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S000.holds0_6 1460 2333 (by decide +kernel)) (Block.ok.part Edge16S018S000.holds0_7 0 471 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S000.data0_5 2745 1047) (Block.part Edge16S018S000.data0_6 0 1460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S000.holds0_5 2745 1047 (by decide +kernel)) (Block.ok.part Edge16S018S000.holds0_6 0 1460 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.part Edge16S018S000.data0_5 312 2433)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S018S000.holds0_5 312 2433 (by decide +kernel))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S000.data0_4 1790 2003) (Block.part Edge16S018S000.data0_5 0 312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S000.holds0_4 1790 2003 (by decide +kernel)) (Block.ok.part Edge16S018S000.holds0_5 0 312 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S000.data0_3 3121 672) (Block.part Edge16S018S000.data0_4 0 1790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S000.holds0_3 3121 672 (by decide +kernel)) (Block.ok.part Edge16S018S000.holds0_4 0 1790 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.part Edge16S018S000.data0_3 582 2539)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S018S000.holds0_3 582 2539 (by decide +kernel))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S000.data0_2 1765 2028) (Block.part Edge16S018S000.data0_3 0 582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S000.holds0_2 1765 2028 (by decide +kernel)) (Block.ok.part Edge16S018S000.holds0_3 0 582 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S000.data0_1 2907 886) (Block.part Edge16S018S000.data0_2 0 1765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S000.holds0_1 2907 886 (by decide +kernel)) (Block.ok.part Edge16S018S000.holds0_2 0 1765 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.part Edge16S018S000.data0_1 360 2547)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S018S000.holds0_1 360 2547 (by decide +kernel))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S018S000.data0_0 1849 1943) (Block.part Edge16S018S000.data0_1 0 360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S018S000.holds0_0 1849 1943 (by decide +kernel)) (Block.ok.part Edge16S018S000.holds0_1 0 360 (by decide +kernel)))
