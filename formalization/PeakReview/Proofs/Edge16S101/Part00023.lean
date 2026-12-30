module

public import PeakReview.Proofs.Edge16S101.Part00017

/-! Terminal root 16. The kernel checks every transition on 145,114 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S003.data0_10 2592 1378) (Block.part Edge16S101S003.data0_11 0 3676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S003.holds0_10 2592 1378 (by decide +kernel)) (Block.ok.part Edge16S101S003.holds0_11 0 3676 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S003.data0_9 1569 2401) (Block.part Edge16S101S003.data0_10 0 2592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S003.holds0_9 1569 2401 (by decide +kernel)) (Block.ok.part Edge16S101S003.holds0_10 0 2592 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S003.data0_8 694 3276) (Block.part Edge16S101S003.data0_9 0 1569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S003.holds0_8 694 3276 (by decide +kernel)) (Block.ok.part Edge16S101S003.holds0_9 0 1569 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S003.data0_6 3645 325) (Block.add Edge16S101S003.data0_7 (Block.part Edge16S101S003.data0_8 0 694)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S003.holds0_6 3645 325 (by decide +kernel)) (Block.ok.add Edge16S101S003.holds0_7 (Block.ok.part Edge16S101S003.holds0_8 0 694 (by decide +kernel))))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S003.data0_5 2660 1310) (Block.part Edge16S101S003.data0_6 0 3645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S003.holds0_5 2660 1310 (by decide +kernel)) (Block.ok.part Edge16S101S003.holds0_6 0 3645 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S003.data0_4 1717 2253) (Block.part Edge16S101S003.data0_5 0 2660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S003.holds0_4 1717 2253 (by decide +kernel)) (Block.ok.part Edge16S101S003.holds0_5 0 2660 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S003.data0_3 697 3273) (Block.part Edge16S101S003.data0_4 0 1717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S003.holds0_3 697 3273 (by decide +kernel)) (Block.ok.part Edge16S101S003.holds0_4 0 1717 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S003.data0_1 3607 363) (Block.add Edge16S101S003.data0_2 (Block.part Edge16S101S003.data0_3 0 697)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S003.holds0_1 3607 363 (by decide +kernel)) (Block.ok.add Edge16S101S003.holds0_2 (Block.ok.part Edge16S101S003.holds0_3 0 697 (by decide +kernel))))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S003.data0_0 2557 1413) (Block.part Edge16S101S003.data0_1 0 3607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S003.holds0_0 2557 1413 (by decide +kernel)) (Block.ok.part Edge16S101S003.holds0_1 0 3607 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S002.data0_12 1524 2446) (Block.part Edge16S101S003.data0_0 0 2557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S002.holds0_12 1524 2446 (by decide +kernel)) (Block.ok.part Edge16S101S003.holds0_0 0 2557 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S002.data0_11 446 3524) (Block.part Edge16S101S002.data0_12 0 1524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S002.holds0_11 446 3524 (by decide +kernel)) (Block.ok.part Edge16S101S002.holds0_12 0 1524 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S002.data0_9 3495 475) (Block.add Edge16S101S002.data0_10 (Block.part Edge16S101S002.data0_11 0 446)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S002.holds0_9 3495 475 (by decide +kernel)) (Block.ok.add Edge16S101S002.holds0_10 (Block.ok.part Edge16S101S002.holds0_11 0 446 (by decide +kernel))))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S002.data0_8 2607 1363) (Block.part Edge16S101S002.data0_9 0 3495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S002.holds0_8 2607 1363 (by decide +kernel)) (Block.ok.part Edge16S101S002.holds0_9 0 3495 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S002.data0_7 1626 2344) (Block.part Edge16S101S002.data0_8 0 2607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S002.holds0_7 1626 2344 (by decide +kernel)) (Block.ok.part Edge16S101S002.holds0_8 0 2607 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S002.data0_6 643 3327) (Block.part Edge16S101S002.data0_7 0 1626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S002.holds0_6 643 3327 (by decide +kernel)) (Block.ok.part Edge16S101S002.holds0_7 0 1626 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S002.data0_4 3500 470) (Block.add Edge16S101S002.data0_5 (Block.part Edge16S101S002.data0_6 0 643)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S002.holds0_4 3500 470 (by decide +kernel)) (Block.ok.add Edge16S101S002.holds0_5 (Block.ok.part Edge16S101S002.holds0_6 0 643 (by decide +kernel))))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S002.data0_3 2497 1473) (Block.part Edge16S101S002.data0_4 0 3500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S002.holds0_3 2497 1473 (by decide +kernel)) (Block.ok.part Edge16S101S002.holds0_4 0 3500 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S002.data0_2 1515 2455) (Block.part Edge16S101S002.data0_3 0 2497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S002.holds0_2 1515 2455 (by decide +kernel)) (Block.ok.part Edge16S101S002.holds0_3 0 2497 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S002.data0_1 560 3410) (Block.part Edge16S101S002.data0_2 0 1515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S002.holds0_1 560 3410 (by decide +kernel)) (Block.ok.part Edge16S101S002.holds0_2 0 1515 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S001.data0_12 3693 278) (Block.add Edge16S101S002.data0_0 (Block.part Edge16S101S002.data0_1 0 560)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S001.holds0_12 3693 278 (by decide +kernel)) (Block.ok.add Edge16S101S002.holds0_0 (Block.ok.part Edge16S101S002.holds0_1 0 560 (by decide +kernel))))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S001.data0_11 2946 1024) (Block.part Edge16S101S001.data0_12 0 3693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S001.holds0_11 2946 1024 (by decide +kernel)) (Block.ok.part Edge16S101S001.holds0_12 0 3693 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S001.data0_10 2183 1787) (Block.part Edge16S101S001.data0_11 0 2946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S001.holds0_10 2183 1787 (by decide +kernel)) (Block.ok.part Edge16S101S001.holds0_11 0 2946 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S001.data0_9 1592 2378) (Block.part Edge16S101S001.data0_10 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S001.holds0_9 1592 2378 (by decide +kernel)) (Block.ok.part Edge16S101S001.holds0_10 0 2183 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S001.data0_8 871 3099) (Block.part Edge16S101S001.data0_9 0 1592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S001.holds0_8 871 3099 (by decide +kernel)) (Block.ok.part Edge16S101S001.holds0_9 0 1592 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S001.data0_7 395 3575) (Block.part Edge16S101S001.data0_8 0 871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S001.holds0_7 395 3575 (by decide +kernel)) (Block.ok.part Edge16S101S001.holds0_8 0 871 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S001.data0_5 3754 216) (Block.add Edge16S101S001.data0_6 (Block.part Edge16S101S001.data0_7 0 395)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S001.holds0_5 3754 216 (by decide +kernel)) (Block.ok.add Edge16S101S001.holds0_6 (Block.ok.part Edge16S101S001.holds0_7 0 395 (by decide +kernel))))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S001.data0_4 3065 905) (Block.part Edge16S101S001.data0_5 0 3754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S001.holds0_4 3065 905 (by decide +kernel)) (Block.ok.part Edge16S101S001.holds0_5 0 3754 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S001.data0_3 2453 1517) (Block.part Edge16S101S001.data0_4 0 3065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S001.holds0_3 2453 1517 (by decide +kernel)) (Block.ok.part Edge16S101S001.holds0_4 0 3065 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S001.data0_2 1506 2464) (Block.part Edge16S101S001.data0_3 0 2453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S001.holds0_2 1506 2464 (by decide +kernel)) (Block.ok.part Edge16S101S001.holds0_3 0 2453 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S001.data0_1 522 3448) (Block.part Edge16S101S001.data0_2 0 1506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S001.holds0_1 522 3448 (by decide +kernel)) (Block.ok.part Edge16S101S001.holds0_2 0 1506 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S000.data0_12 3499 471) (Block.add Edge16S101S001.data0_0 (Block.part Edge16S101S001.data0_1 0 522)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S000.holds0_12 3499 471 (by decide +kernel)) (Block.ok.add Edge16S101S001.holds0_0 (Block.ok.part Edge16S101S001.holds0_1 0 522 (by decide +kernel))))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S000.data0_11 2542 1428) (Block.part Edge16S101S000.data0_12 0 3499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S000.holds0_11 2542 1428 (by decide +kernel)) (Block.ok.part Edge16S101S000.holds0_12 0 3499 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S000.data0_10 1834 2136) (Block.part Edge16S101S000.data0_11 0 2542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S000.holds0_10 1834 2136 (by decide +kernel)) (Block.ok.part Edge16S101S000.holds0_11 0 2542 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S000.data0_9 1000 2970) (Block.part Edge16S101S000.data0_10 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S000.holds0_9 1000 2970 (by decide +kernel)) (Block.ok.part Edge16S101S000.holds0_10 0 1834 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S000.data0_8 252 3718) (Block.part Edge16S101S000.data0_9 0 1000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S000.holds0_8 252 3718 (by decide +kernel)) (Block.ok.part Edge16S101S000.holds0_9 0 1000 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S101S000.data0_6 3536 434) (Block.add Edge16S101S000.data0_7 (Block.part Edge16S101S000.data0_8 0 252)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S101S000.holds0_6 3536 434 (by decide +kernel)) (Block.ok.add Edge16S101S000.holds0_7 (Block.ok.part Edge16S101S000.holds0_8 0 252 (by decide +kernel))))
