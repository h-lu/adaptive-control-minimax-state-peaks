module

public import PeakReview.Proofs.Edge16S092S000.Part00003
public import PeakReview.Proofs.Edge16S092S001.Part00005
public import PeakReview.Proofs.Edge16S092S002.Part00006
public import PeakReview.Proofs.Edge16S092S003.Part00007
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S092.Data

/-! Terminal root 16. The kernel checks every transition on 168,070 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds25_45 : Block.ok 16 data25_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S003.data0_9 3592 327) Edge16S092S003.data0_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S003.holds0_9 3592 327 (by decide +kernel)) Edge16S092S003.holds0_10)

theorem holds25_44 : Block.ok 16 data25_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S003.data0_8 3112 806) (Block.part Edge16S092S003.data0_9 0 3592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S003.holds0_8 3112 806 (by decide +kernel)) (Block.ok.part Edge16S092S003.holds0_9 0 3592 (by decide +kernel)))

theorem holds25_43 : Block.ok 16 data25_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S003.data0_7 2646 1273) (Block.part Edge16S092S003.data0_8 0 3112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S003.holds0_7 2646 1273 (by decide +kernel)) (Block.ok.part Edge16S092S003.holds0_8 0 3112 (by decide +kernel)))

theorem holds25_42 : Block.ok 16 data25_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S003.data0_6 2336 1582) (Block.part Edge16S092S003.data0_7 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S003.holds0_6 2336 1582 (by decide +kernel)) (Block.ok.part Edge16S092S003.holds0_7 0 2646 (by decide +kernel)))

theorem holds25_41 : Block.ok 16 data25_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S003.data0_5 2024 1895) (Block.part Edge16S092S003.data0_6 0 2336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S003.holds0_5 2024 1895 (by decide +kernel)) (Block.ok.part Edge16S092S003.holds0_6 0 2336 (by decide +kernel)))

theorem holds25_40 : Block.ok 16 data25_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S003.data0_4 1793 2125) (Block.part Edge16S092S003.data0_5 0 2024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S003.holds0_4 1793 2125 (by decide +kernel)) (Block.ok.part Edge16S092S003.holds0_5 0 2024 (by decide +kernel)))

theorem holds25_39 : Block.ok 16 data25_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S003.data0_3 1546 2373) (Block.part Edge16S092S003.data0_4 0 1793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S003.holds0_3 1546 2373 (by decide +kernel)) (Block.ok.part Edge16S092S003.holds0_4 0 1793 (by decide +kernel)))

theorem holds25_38 : Block.ok 16 data25_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S003.data0_2 1235 2683) (Block.part Edge16S092S003.data0_3 0 1546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S003.holds0_2 1235 2683 (by decide +kernel)) (Block.ok.part Edge16S092S003.holds0_3 0 1546 (by decide +kernel)))

theorem holds25_37 : Block.ok 16 data25_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S003.data0_1 973 2946) (Block.part Edge16S092S003.data0_2 0 1235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S003.holds0_1 973 2946 (by decide +kernel)) (Block.ok.part Edge16S092S003.holds0_2 0 1235 (by decide +kernel)))

theorem holds25_36 : Block.ok 16 data25_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S003.data0_0 637 3281) (Block.part Edge16S092S003.data0_1 0 973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S003.holds0_0 637 3281 (by decide +kernel)) (Block.ok.part Edge16S092S003.holds0_1 0 973 (by decide +kernel)))

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S002.data0_10 370 3549) (Block.part Edge16S092S003.data0_0 0 637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S002.holds0_10 370 3549 (by decide +kernel)) (Block.ok.part Edge16S092S003.holds0_0 0 637 (by decide +kernel)))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S002.data0_9 72 3846) (Block.part Edge16S092S002.data0_10 0 370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S002.holds0_9 72 3846 (by decide +kernel)) (Block.ok.part Edge16S092S002.holds0_10 0 370 (by decide +kernel)))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S002.data0_7 3751 167) (Block.add Edge16S092S002.data0_8 (Block.part Edge16S092S002.data0_9 0 72)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S002.holds0_7 3751 167 (by decide +kernel)) (Block.ok.add Edge16S092S002.holds0_8 (Block.ok.part Edge16S092S002.holds0_9 0 72 (by decide +kernel))))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S002.data0_6 3365 554) (Block.part Edge16S092S002.data0_7 0 3751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S002.holds0_6 3365 554 (by decide +kernel)) (Block.ok.part Edge16S092S002.holds0_7 0 3751 (by decide +kernel)))

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S002.data0_5 2900 1018) (Block.part Edge16S092S002.data0_6 0 3365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S002.holds0_5 2900 1018 (by decide +kernel)) (Block.ok.part Edge16S092S002.holds0_6 0 3365 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S002.data0_4 2392 1527) (Block.part Edge16S092S002.data0_5 0 2900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S002.holds0_4 2392 1527 (by decide +kernel)) (Block.ok.part Edge16S092S002.holds0_5 0 2900 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S002.data0_3 2174 1744) (Block.part Edge16S092S002.data0_4 0 2392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S002.holds0_3 2174 1744 (by decide +kernel)) (Block.ok.part Edge16S092S002.holds0_4 0 2392 (by decide +kernel)))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S002.data0_2 2079 1840) (Block.part Edge16S092S002.data0_3 0 2174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S002.holds0_2 2079 1840 (by decide +kernel)) (Block.ok.part Edge16S092S002.holds0_3 0 2174 (by decide +kernel)))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S002.data0_1 1858 2060) (Block.part Edge16S092S002.data0_2 0 2079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S002.holds0_1 1858 2060 (by decide +kernel)) (Block.ok.part Edge16S092S002.holds0_2 0 2079 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S002.data0_0 1643 2275) (Block.part Edge16S092S002.data0_1 0 1858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S002.holds0_0 1643 2275 (by decide +kernel)) (Block.ok.part Edge16S092S002.holds0_1 0 1858 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S001.data0_10 1300 2619) (Block.part Edge16S092S002.data0_0 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S001.holds0_10 1300 2619 (by decide +kernel)) (Block.ok.part Edge16S092S002.holds0_0 0 1643 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S001.data0_9 763 3155) (Block.part Edge16S092S001.data0_10 0 1300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S001.holds0_9 763 3155 (by decide +kernel)) (Block.ok.part Edge16S092S001.holds0_10 0 1300 (by decide +kernel)))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S001.data0_8 611 3308) (Block.part Edge16S092S001.data0_9 0 763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S001.holds0_8 611 3308 (by decide +kernel)) (Block.ok.part Edge16S092S001.holds0_9 0 763 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S001.data0_7 569 3349) (Block.part Edge16S092S001.data0_8 0 611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S001.holds0_7 569 3349 (by decide +kernel)) (Block.ok.part Edge16S092S001.holds0_8 0 611 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S001.data0_6 700 3219) (Block.part Edge16S092S001.data0_7 0 569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S001.holds0_6 700 3219 (by decide +kernel)) (Block.ok.part Edge16S092S001.holds0_7 0 569 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S001.data0_5 645 3273) (Block.part Edge16S092S001.data0_6 0 700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S001.holds0_5 645 3273 (by decide +kernel)) (Block.ok.part Edge16S092S001.holds0_6 0 700 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S001.data0_4 480 3439) (Block.part Edge16S092S001.data0_5 0 645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S001.holds0_4 480 3439 (by decide +kernel)) (Block.ok.part Edge16S092S001.holds0_5 0 645 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S001.data0_3 282 3636) (Block.part Edge16S092S001.data0_4 0 480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S001.holds0_3 282 3636 (by decide +kernel)) (Block.ok.part Edge16S092S001.holds0_4 0 480 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S001.data0_1 3860 58) (Block.add Edge16S092S001.data0_2 (Block.part Edge16S092S001.data0_3 0 282)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S001.holds0_1 3860 58 (by decide +kernel)) (Block.ok.add Edge16S092S001.holds0_2 (Block.ok.part Edge16S092S001.holds0_3 0 282 (by decide +kernel))))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S001.data0_0 3857 61) (Block.part Edge16S092S001.data0_1 0 3860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S001.holds0_0 3857 61 (by decide +kernel)) (Block.ok.part Edge16S092S001.holds0_1 0 3860 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.part Edge16S092S001.data0_0 365 3492)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S092S001.holds0_0 365 3492 (by decide +kernel))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S000.data0_10 1011 2908) (Block.part Edge16S092S001.data0_0 0 365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S000.holds0_10 1011 2908 (by decide +kernel)) (Block.ok.part Edge16S092S001.holds0_0 0 365 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S000.data0_9 1637 2281) (Block.part Edge16S092S000.data0_10 0 1011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S000.holds0_9 1637 2281 (by decide +kernel)) (Block.ok.part Edge16S092S000.holds0_10 0 1011 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S000.data0_8 2595 1324) (Block.part Edge16S092S000.data0_9 0 1637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S000.holds0_8 2595 1324 (by decide +kernel)) (Block.ok.part Edge16S092S000.holds0_9 0 1637 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S000.data0_7 3238 680) (Block.part Edge16S092S000.data0_8 0 2595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S000.holds0_7 3238 680 (by decide +kernel)) (Block.ok.part Edge16S092S000.holds0_8 0 2595 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.part Edge16S092S000.data0_7 291 2947)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S092S000.holds0_7 291 2947 (by decide +kernel))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S000.data0_6 1512 2407) (Block.part Edge16S092S000.data0_7 0 291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S000.holds0_6 1512 2407 (by decide +kernel)) (Block.ok.part Edge16S092S000.holds0_7 0 291 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S000.data0_5 2516 1402) (Block.part Edge16S092S000.data0_6 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S000.holds0_5 2516 1402 (by decide +kernel)) (Block.ok.part Edge16S092S000.holds0_6 0 1512 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S000.data0_4 3830 89) (Block.part Edge16S092S000.data0_5 0 2516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S000.holds0_4 3830 89 (by decide +kernel)) (Block.ok.part Edge16S092S000.holds0_5 0 2516 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.part Edge16S092S000.data0_4 1028 2802)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S092S000.holds0_4 1028 2802 (by decide +kernel))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S000.data0_3 2598 1320) (Block.part Edge16S092S000.data0_4 0 1028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S000.holds0_3 2598 1320 (by decide +kernel)) (Block.ok.part Edge16S092S000.holds0_4 0 1028 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S000.data0_2 3622 297) (Block.part Edge16S092S000.data0_3 0 2598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S000.holds0_2 3622 297 (by decide +kernel)) (Block.ok.part Edge16S092S000.holds0_3 0 2598 (by decide +kernel)))
