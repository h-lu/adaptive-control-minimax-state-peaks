module

public import PeakReview.Proofs.Edge16S049.Part00020

/-! Terminal root 16. The kernel checks every transition on 165,581 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S049
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2893 1093) (Block.part data21_4 0 2601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2893 1093 (by decide +kernel)) (Block.ok.part holds21_4 0 2601 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 3206 780) (Block.part data21_3 0 2893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3206 780 (by decide +kernel)) (Block.ok.part holds21_3 0 2893 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3485 501) (Block.part data21_2 0 3206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3485 501 (by decide +kernel)) (Block.ok.part holds21_2 0 3206 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3776 209) (Block.part data21_1 0 3485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3776 209 (by decide +kernel)) (Block.ok.part holds21_1 0 3485 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3776)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3776 (by decide +kernel))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.part data20_28 83 3830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_28 83 3830 (by decide +kernel))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_27 93 3819) (Block.part data20_28 0 83))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 93 3819 (by decide +kernel)) (Block.ok.part holds20_28 0 83 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_26 110 3803) (Block.part data20_27 0 93))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 110 3803 (by decide +kernel)) (Block.ok.part holds20_27 0 93 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_24 3866 46) (Block.add data20_25 (Block.part data20_26 0 110)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 3866 46 (by decide +kernel)) (Block.ok.add holds20_25 (Block.ok.part holds20_26 0 110 (by decide +kernel))))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_23 3743 170) (Block.part data20_24 0 3866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3743 170 (by decide +kernel)) (Block.ok.part holds20_24 0 3866 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_22 3571 341) (Block.part data20_23 0 3743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3571 341 (by decide +kernel)) (Block.ok.part holds20_23 0 3743 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_21 3527 385) (Block.part data20_22 0 3571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 3527 385 (by decide +kernel)) (Block.ok.part holds20_22 0 3571 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_20 3452 461) (Block.part data20_21 0 3527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3452 461 (by decide +kernel)) (Block.ok.part holds20_21 0 3527 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_19 3471 441) (Block.part data20_20 0 3452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 3471 441 (by decide +kernel)) (Block.ok.part holds20_20 0 3452 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_18 3477 435) (Block.part data20_19 0 3471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3477 435 (by decide +kernel)) (Block.ok.part holds20_19 0 3471 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_17 3368 545) (Block.part data20_18 0 3477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3368 545 (by decide +kernel)) (Block.ok.part holds20_18 0 3477 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_16 3289 623) (Block.part data20_17 0 3368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3289 623 (by decide +kernel)) (Block.ok.part holds20_17 0 3368 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_15 3282 630) (Block.part data20_16 0 3289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3282 630 (by decide +kernel)) (Block.ok.part holds20_16 0 3289 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_14 3323 590) (Block.part data20_15 0 3282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3323 590 (by decide +kernel)) (Block.ok.part holds20_15 0 3282 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_13 3362 550) (Block.part data20_14 0 3323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 3362 550 (by decide +kernel)) (Block.ok.part holds20_14 0 3323 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 3435 477) (Block.part data20_13 0 3362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3435 477 (by decide +kernel)) (Block.ok.part holds20_13 0 3362 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 3280 633) (Block.part data20_12 0 3435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3280 633 (by decide +kernel)) (Block.ok.part holds20_12 0 3435 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 3121 791) (Block.part data20_11 0 3280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3121 791 (by decide +kernel)) (Block.ok.part holds20_11 0 3280 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 2905 1007) (Block.part data20_10 0 3121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2905 1007 (by decide +kernel)) (Block.ok.part holds20_10 0 3121 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 2626 1287) (Block.part data20_9 0 2905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2626 1287 (by decide +kernel)) (Block.ok.part holds20_9 0 2905 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 2343 1569) (Block.part data20_8 0 2626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2343 1569 (by decide +kernel)) (Block.ok.part holds20_8 0 2626 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 1961 1951) (Block.part data20_7 0 2343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1961 1951 (by decide +kernel)) (Block.ok.part holds20_7 0 2343 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1753 2160) (Block.part data20_6 0 1961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1753 2160 (by decide +kernel)) (Block.ok.part holds20_6 0 1961 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 1428 2484) (Block.part data20_5 0 1753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1428 2484 (by decide +kernel)) (Block.ok.part holds20_5 0 1753 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 1139 2773) (Block.part data20_4 0 1428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1139 2773 (by decide +kernel)) (Block.ok.part holds20_4 0 1428 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 758 3155) (Block.part data20_3 0 1139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 758 3155 (by decide +kernel)) (Block.ok.part holds20_3 0 1139 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 385 3527) (Block.part data20_2 0 758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 385 3527 (by decide +kernel)) (Block.ok.part holds20_2 0 758 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 385 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_26 3115 805) data19_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 3115 805 (by decide +kernel)) holds19_27)

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_25 2259 1661) (Block.part data19_26 0 3115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 2259 1661 (by decide +kernel)) (Block.ok.part holds19_26 0 3115 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_24 1431 2489) (Block.part data19_25 0 2259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 1431 2489 (by decide +kernel)) (Block.ok.part holds19_25 0 2259 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_23 446 3474) (Block.part data19_24 0 1431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 446 3474 (by decide +kernel)) (Block.ok.part holds19_24 0 1431 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_21 3407 513) (Block.add data19_22 (Block.part data19_23 0 446)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3407 513 (by decide +kernel)) (Block.ok.add holds19_22 (Block.ok.part holds19_23 0 446 (by decide +kernel))))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_20 2525 1395) (Block.part data19_21 0 3407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2525 1395 (by decide +kernel)) (Block.ok.part holds19_21 0 3407 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_19 1745 2175) (Block.part data19_20 0 2525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1745 2175 (by decide +kernel)) (Block.ok.part holds19_20 0 2525 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_18 999 2921) (Block.part data19_19 0 1745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 999 2921 (by decide +kernel)) (Block.ok.part holds19_19 0 1745 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_17 103 3817) (Block.part data19_18 0 999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 103 3817 (by decide +kernel)) (Block.ok.part holds19_18 0 999 (by decide +kernel)))
