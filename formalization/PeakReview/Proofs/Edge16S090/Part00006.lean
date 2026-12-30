module

public import PeakReview.Proofs.Edge16S090S000.Part00004
public import PeakReview.Proofs.Edge16S090S001.Part00005
public import PeakReview.Proofs.Edge16S090S002.Part00005
public import PeakReview.Proofs.Edge16S090S003.Part00006
public import PeakReview.Proofs.Edge16S090S004.Part00006
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S090.Data

/-! Terminal root 16. The kernel checks every transition on 167,202 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds25_66 : Block.ok 16 data25_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S004.data0_11 3313 637) Edge16S090S004.data0_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S004.holds0_11 3313 637 (by decide +kernel)) Edge16S090S004.holds0_12)

theorem holds25_65 : Block.ok 16 data25_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S004.data0_10 2643 1306) (Block.part Edge16S090S004.data0_11 0 3313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S004.holds0_10 2643 1306 (by decide +kernel)) (Block.ok.part Edge16S090S004.holds0_11 0 3313 (by decide +kernel)))

theorem holds25_64 : Block.ok 16 data25_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S004.data0_9 1944 2006) (Block.part Edge16S090S004.data0_10 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S004.holds0_9 1944 2006 (by decide +kernel)) (Block.ok.part Edge16S090S004.holds0_10 0 2643 (by decide +kernel)))

theorem holds25_63 : Block.ok 16 data25_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S004.data0_8 1386 2563) (Block.part Edge16S090S004.data0_9 0 1944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S004.holds0_8 1386 2563 (by decide +kernel)) (Block.ok.part Edge16S090S004.holds0_9 0 1944 (by decide +kernel)))

theorem holds25_62 : Block.ok 16 data25_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S004.data0_7 831 3119) (Block.part Edge16S090S004.data0_8 0 1386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S004.holds0_7 831 3119 (by decide +kernel)) (Block.ok.part Edge16S090S004.holds0_8 0 1386 (by decide +kernel)))

theorem holds25_61 : Block.ok 16 data25_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S004.data0_6 266 3683) (Block.part Edge16S090S004.data0_7 0 831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S004.holds0_6 266 3683 (by decide +kernel)) (Block.ok.part Edge16S090S004.holds0_7 0 831 (by decide +kernel)))

theorem holds25_60 : Block.ok 16 data25_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S004.data0_4 3651 298) (Block.add Edge16S090S004.data0_5 (Block.part Edge16S090S004.data0_6 0 266)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S004.holds0_4 3651 298 (by decide +kernel)) (Block.ok.add Edge16S090S004.holds0_5 (Block.ok.part Edge16S090S004.holds0_6 0 266 (by decide +kernel))))

theorem holds25_59 : Block.ok 16 data25_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S004.data0_3 3028 922) (Block.part Edge16S090S004.data0_4 0 3651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S004.holds0_3 3028 922 (by decide +kernel)) (Block.ok.part Edge16S090S004.holds0_4 0 3651 (by decide +kernel)))

theorem holds25_58 : Block.ok 16 data25_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S004.data0_2 2392 1557) (Block.part Edge16S090S004.data0_3 0 3028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S004.holds0_2 2392 1557 (by decide +kernel)) (Block.ok.part Edge16S090S004.holds0_3 0 3028 (by decide +kernel)))

theorem holds25_57 : Block.ok 16 data25_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S004.data0_1 1896 2054) (Block.part Edge16S090S004.data0_2 0 2392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S004.holds0_1 1896 2054 (by decide +kernel)) (Block.ok.part Edge16S090S004.holds0_2 0 2392 (by decide +kernel)))

theorem holds25_56 : Block.ok 16 data25_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S004.data0_0 1285 2664) (Block.part Edge16S090S004.data0_1 0 1896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S004.holds0_0 1285 2664 (by decide +kernel)) (Block.ok.part Edge16S090S004.holds0_1 0 1896 (by decide +kernel)))

theorem holds25_55 : Block.ok 16 data25_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S003.data0_12 788 3162) (Block.part Edge16S090S004.data0_0 0 1285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S003.holds0_12 788 3162 (by decide +kernel)) (Block.ok.part Edge16S090S004.holds0_0 0 1285 (by decide +kernel)))

theorem holds25_54 : Block.ok 16 data25_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S003.data0_11 449 3501) (Block.part Edge16S090S003.data0_12 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S003.holds0_11 449 3501 (by decide +kernel)) (Block.ok.part Edge16S090S003.holds0_12 0 788 (by decide +kernel)))

theorem holds25_53 : Block.ok 16 data25_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S003.data0_9 3935 15) (Block.add Edge16S090S003.data0_10 (Block.part Edge16S090S003.data0_11 0 449)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S003.holds0_9 3935 15 (by decide +kernel)) (Block.ok.add Edge16S090S003.holds0_10 (Block.ok.part Edge16S090S003.holds0_11 0 449 (by decide +kernel))))

theorem holds25_52 : Block.ok 16 data25_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S003.data0_8 3467 482) (Block.part Edge16S090S003.data0_9 0 3935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S003.holds0_8 3467 482 (by decide +kernel)) (Block.ok.part Edge16S090S003.holds0_9 0 3935 (by decide +kernel)))

theorem holds25_51 : Block.ok 16 data25_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S003.data0_7 3000 950) (Block.part Edge16S090S003.data0_8 0 3467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S003.holds0_7 3000 950 (by decide +kernel)) (Block.ok.part Edge16S090S003.holds0_8 0 3467 (by decide +kernel)))

theorem holds25_50 : Block.ok 16 data25_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S003.data0_6 2593 1356) (Block.part Edge16S090S003.data0_7 0 3000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S003.holds0_6 2593 1356 (by decide +kernel)) (Block.ok.part Edge16S090S003.holds0_7 0 3000 (by decide +kernel)))

theorem holds25_49 : Block.ok 16 data25_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S003.data0_5 2228 1722) (Block.part Edge16S090S003.data0_6 0 2593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S003.holds0_5 2228 1722 (by decide +kernel)) (Block.ok.part Edge16S090S003.holds0_6 0 2593 (by decide +kernel)))

theorem holds25_48 : Block.ok 16 data25_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S003.data0_4 1751 2198) (Block.part Edge16S090S003.data0_5 0 2228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S003.holds0_4 1751 2198 (by decide +kernel)) (Block.ok.part Edge16S090S003.holds0_5 0 2228 (by decide +kernel)))

theorem holds25_47 : Block.ok 16 data25_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S003.data0_3 1446 2504) (Block.part Edge16S090S003.data0_4 0 1751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S003.holds0_3 1446 2504 (by decide +kernel)) (Block.ok.part Edge16S090S003.holds0_4 0 1751 (by decide +kernel)))

theorem holds25_46 : Block.ok 16 data25_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S003.data0_2 1374 2575) (Block.part Edge16S090S003.data0_3 0 1446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S003.holds0_2 1374 2575 (by decide +kernel)) (Block.ok.part Edge16S090S003.holds0_3 0 1446 (by decide +kernel)))

theorem holds25_45 : Block.ok 16 data25_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S003.data0_1 1385 2565) (Block.part Edge16S090S003.data0_2 0 1374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S003.holds0_1 1385 2565 (by decide +kernel)) (Block.ok.part Edge16S090S003.holds0_2 0 1374 (by decide +kernel)))

theorem holds25_44 : Block.ok 16 data25_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S003.data0_0 1325 2624) (Block.part Edge16S090S003.data0_1 0 1385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S003.holds0_0 1325 2624 (by decide +kernel)) (Block.ok.part Edge16S090S003.holds0_1 0 1385 (by decide +kernel)))

theorem holds25_43 : Block.ok 16 data25_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_12 1399 2551) (Block.part Edge16S090S003.data0_0 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_12 1399 2551 (by decide +kernel)) (Block.ok.part Edge16S090S003.holds0_0 0 1325 (by decide +kernel)))

theorem holds25_42 : Block.ok 16 data25_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_11 1478 2472) (Block.part Edge16S090S002.data0_12 0 1399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_11 1478 2472 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_12 0 1399 (by decide +kernel)))

theorem holds25_41 : Block.ok 16 data25_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_10 1544 2405) (Block.part Edge16S090S002.data0_11 0 1478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_10 1544 2405 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_11 0 1478 (by decide +kernel)))

theorem holds25_40 : Block.ok 16 data25_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_9 1494 2456) (Block.part Edge16S090S002.data0_10 0 1544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_9 1494 2456 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_10 0 1544 (by decide +kernel)))

theorem holds25_39 : Block.ok 16 data25_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_8 1419 2530) (Block.part Edge16S090S002.data0_9 0 1494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_8 1419 2530 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_9 0 1494 (by decide +kernel)))

theorem holds25_38 : Block.ok 16 data25_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_7 1413 2537) (Block.part Edge16S090S002.data0_8 0 1419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_7 1413 2537 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_8 0 1419 (by decide +kernel)))

theorem holds25_37 : Block.ok 16 data25_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_6 1349 2600) (Block.part Edge16S090S002.data0_7 0 1413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_6 1349 2600 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_7 0 1413 (by decide +kernel)))

theorem holds25_36 : Block.ok 16 data25_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_5 1521 2429) (Block.part Edge16S090S002.data0_6 0 1349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_5 1521 2429 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_6 0 1349 (by decide +kernel)))

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_4 1709 2240) (Block.part Edge16S090S002.data0_5 0 1521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_4 1709 2240 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_5 0 1521 (by decide +kernel)))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_3 1936 2014) (Block.part Edge16S090S002.data0_4 0 1709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_3 1936 2014 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_4 0 1709 (by decide +kernel)))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_2 2270 1679) (Block.part Edge16S090S002.data0_3 0 1936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_2 2270 1679 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_3 0 1936 (by decide +kernel)))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_1 2542 1408) (Block.part Edge16S090S002.data0_2 0 2270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_1 2542 1408 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_2 0 2270 (by decide +kernel)))

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S002.data0_0 2969 980) (Block.part Edge16S090S002.data0_1 0 2542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S002.holds0_0 2969 980 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_1 0 2542 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_12 3326 624) (Block.part Edge16S090S002.data0_0 0 2969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_12 3326 624 (by decide +kernel)) (Block.ok.part Edge16S090S002.holds0_0 0 2969 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_11 3741 209) (Block.part Edge16S090S001.data0_12 0 3326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_11 3741 209 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_12 0 3326 (by decide +kernel)))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.part Edge16S090S001.data0_11 241 3500)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S090S001.holds0_11 241 3500 (by decide +kernel))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_10 607 3342) (Block.part Edge16S090S001.data0_11 0 241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_10 607 3342 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_11 0 241 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_9 944 3006) (Block.part Edge16S090S001.data0_10 0 607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_9 944 3006 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_10 0 607 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S090S001.data0_8 1322 2627) (Block.part Edge16S090S001.data0_9 0 944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S090S001.holds0_8 1322 2627 (by decide +kernel)) (Block.ok.part Edge16S090S001.holds0_9 0 944 (by decide +kernel)))
