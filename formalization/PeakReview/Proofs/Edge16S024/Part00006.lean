module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S024.Data

/-! Terminal root 16. The kernel checks every transition on 161,614 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S024
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds31_0 : Block.ok 16 data31_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := data31_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.part data29_0 596 954)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 596 954 (by decide +kernel))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 596)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 596 (by decide +kernel))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.part data28_1 1520 1461)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 1520 1461 (by decide +kernel))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.part data28_1 450 1070)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 450 1070 (by decide +kernel))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_0 2694 287) (Block.part data28_1 0 450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 2694 287 (by decide +kernel)) (Block.ok.part holds28_1 0 450 (by decide +kernel)))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.part data28_0 2293 401)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 2293 401 (by decide +kernel))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.part data28_0 1474 819)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 1474 819 (by decide +kernel))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.part data28_0 653 821)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 653 821 (by decide +kernel))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 256 397)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 256 397 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 256)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 256 (by decide +kernel))

theorem holds26_15 : Block.ok 16 data26_15 :=
  Block.pass (b := (Block.part data27_7 1151 2572)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_7 1151 2572 (by decide +kernel))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_6 2667 1055) (Block.part data27_7 0 1151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 2667 1055 (by decide +kernel)) (Block.ok.part holds27_7 0 1151 (by decide +kernel)))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.part data27_6 440 2227)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_6 440 2227 (by decide +kernel))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_5 2266 1456) (Block.part data27_6 0 440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 2266 1456 (by decide +kernel)) (Block.ok.part holds27_6 0 440 (by decide +kernel)))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.part data27_5 436 1830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_5 436 1830 (by decide +kernel))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_4 2348 1374) (Block.part data27_5 0 436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 2348 1374 (by decide +kernel)) (Block.ok.part holds27_5 0 436 (by decide +kernel)))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.part data27_4 112 2236)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_4 112 2236 (by decide +kernel))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_3 1473 2249) (Block.part data27_4 0 112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 1473 2249 (by decide +kernel)) (Block.ok.part holds27_4 0 112 (by decide +kernel)))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_2 3103 619) (Block.part data27_3 0 1473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 3103 619 (by decide +kernel)) (Block.ok.part holds27_3 0 1473 (by decide +kernel)))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.part data27_2 1170 1933)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 1170 1933 (by decide +kernel))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_1 3031 691) (Block.part data27_2 0 1170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 3031 691 (by decide +kernel)) (Block.ok.part holds27_2 0 1170 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.part data27_1 1141 1890)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 1141 1890 (by decide +kernel))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_0 3644 78) (Block.part data27_1 0 1141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3644 78 (by decide +kernel)) (Block.ok.part holds27_1 0 1141 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.part data27_0 2355 1289)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 2355 1289 (by decide +kernel))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part data27_0 1126 1229)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1126 1229 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1126)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1126 (by decide +kernel))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.part data26_15 791 3065)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_15 791 3065 (by decide +kernel))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_14 1725 2131) (Block.part data26_15 0 791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 1725 2131 (by decide +kernel)) (Block.ok.part holds26_15 0 791 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_13 2599 1257) (Block.part data26_14 0 1725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 2599 1257 (by decide +kernel)) (Block.ok.part holds26_14 0 1725 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_12 3578 277) (Block.part data26_13 0 2599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 3578 277 (by decide +kernel)) (Block.ok.part holds26_13 0 2599 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.part data26_12 662 2916)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_12 662 2916 (by decide +kernel))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_11 1623 2233) (Block.part data26_12 0 662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 1623 2233 (by decide +kernel)) (Block.ok.part holds26_12 0 662 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_10 2853 1003) (Block.part data26_11 0 1623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 2853 1003 (by decide +kernel)) (Block.ok.part holds26_11 0 1623 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_9 3739 116) (Block.part data26_10 0 2853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 3739 116 (by decide +kernel)) (Block.ok.part holds26_10 0 2853 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.part data26_9 565 3174)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_9 565 3174 (by decide +kernel))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_8 1420 2436) (Block.part data26_9 0 565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 1420 2436 (by decide +kernel)) (Block.ok.part holds26_9 0 565 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_7 2626 1230) (Block.part data26_8 0 1420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 2626 1230 (by decide +kernel)) (Block.ok.part holds26_8 0 1420 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.part data26_7 76 2550)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_7 76 2550 (by decide +kernel))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_6 1351 2504) (Block.part data26_7 0 76))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 1351 2504 (by decide +kernel)) (Block.ok.part holds26_7 0 76 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_5 2533 1323) (Block.part data26_6 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 2533 1323 (by decide +kernel)) (Block.ok.part holds26_6 0 1351 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_4 3836 20) (Block.part data26_5 0 2533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 3836 20 (by decide +kernel)) (Block.ok.part holds26_5 0 2533 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.part data26_4 1595 2241)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_4 1595 2241 (by decide +kernel))
