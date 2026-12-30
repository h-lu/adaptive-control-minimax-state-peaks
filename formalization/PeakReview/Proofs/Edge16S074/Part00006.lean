module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S074.Data

/-! Terminal root 16. The kernel checks every transition on 160,595 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S074
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds31_0 : Block.ok 16 data31_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds30_1 : Block.ok 16 data30_1 :=
  Block.pass (b := (Block.part data31_0 63 51)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 63 51 (by decide +kernel))

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 63)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 63 (by decide +kernel))

theorem holds29_6 : Block.ok 16 data29_6 :=
  Block.pass (b := (Block.part data30_1 1466 693)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_1 1466 693 (by decide +kernel))

theorem holds29_5 : Block.ok 16 data29_5 :=
  Block.pass (b := (Block.part data30_1 1069 397)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_1 1069 397 (by decide +kernel))

theorem holds29_4 : Block.ok 16 data29_4 :=
  Block.pass (b := (Block.part data30_1 467 602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_1 467 602 (by decide +kernel))

theorem holds29_3 : Block.ok 16 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_0 1853 306) (Block.part data30_1 0 467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 1853 306 (by decide +kernel)) (Block.ok.part holds30_1 0 467 (by decide +kernel)))

theorem holds29_2 : Block.ok 16 data29_2 :=
  Block.pass (b := (Block.part data30_0 1129 724)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 1129 724 (by decide +kernel))

theorem holds29_1 : Block.ok 16 data29_1 :=
  Block.pass (b := (Block.part data30_0 428 701)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 428 701 (by decide +kernel))

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 428)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 428 (by decide +kernel))

theorem holds28_10 : Block.ok 16 data28_10 :=
  Block.pass (b := (Block.part data29_6 2001 1654)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_6 2001 1654 (by decide +kernel))

theorem holds28_9 : Block.ok 16 data28_9 :=
  Block.pass (b := (Block.part data29_6 536 1465)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_6 536 1465 (by decide +kernel))

theorem holds28_8 : Block.ok 16 data28_8 :=
  Block.pass (b := (Block.add (Block.part data29_5 2181 1474) (Block.part data29_6 0 536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_5 2181 1474 (by decide +kernel)) (Block.ok.part holds29_6 0 536 (by decide +kernel)))

theorem holds28_7 : Block.ok 16 data28_7 :=
  Block.pass (b := (Block.add (Block.part data29_4 3439 215) (Block.part data29_5 0 2181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_4 3439 215 (by decide +kernel)) (Block.ok.part holds29_5 0 2181 (by decide +kernel)))

theorem holds28_6 : Block.ok 16 data28_6 :=
  Block.pass (b := (Block.part data29_4 1024 2415)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_4 1024 2415 (by decide +kernel))

theorem holds28_5 : Block.ok 16 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_3 2111 1544) (Block.part data29_4 0 1024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 2111 1544 (by decide +kernel)) (Block.ok.part holds29_4 0 1024 (by decide +kernel)))

theorem holds28_4 : Block.ok 16 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_2 3086 568) (Block.part data29_3 0 2111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 3086 568 (by decide +kernel)) (Block.ok.part holds29_3 0 2111 (by decide +kernel)))

theorem holds28_3 : Block.ok 16 data28_3 :=
  Block.pass (b := (Block.part data29_2 250 2836)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_2 250 2836 (by decide +kernel))

theorem holds28_2 : Block.ok 16 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_1 1025 2630) (Block.part data29_2 0 250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 1025 2630 (by decide +kernel)) (Block.ok.part holds29_2 0 250 (by decide +kernel)))

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 2080 1574) (Block.part data29_1 0 1025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 2080 1574 (by decide +kernel)) (Block.ok.part holds29_1 0 1025 (by decide +kernel)))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 2080)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 2080 (by decide +kernel))

theorem holds27_11 : Block.ok 16 data27_11 :=
  Block.pass (b := (Block.part data28_10 533 3469)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_10 533 3469 (by decide +kernel))

theorem holds27_10 : Block.ok 16 data27_10 :=
  Block.pass (b := (Block.add (Block.part data28_9 1674 2328) (Block.part data28_10 0 533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_9 1674 2328 (by decide +kernel)) (Block.ok.part holds28_10 0 533 (by decide +kernel)))

theorem holds27_9 : Block.ok 16 data27_9 :=
  Block.pass (b := (Block.add (Block.part data28_8 2703 1299) (Block.part data28_9 0 1674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_8 2703 1299 (by decide +kernel)) (Block.ok.part holds28_9 0 1674 (by decide +kernel)))

theorem holds27_8 : Block.ok 16 data27_8 :=
  Block.pass (b := (Block.add (Block.part data28_7 3232 770) (Block.part data28_8 0 2703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_7 3232 770 (by decide +kernel)) (Block.ok.part holds28_8 0 2703 (by decide +kernel)))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_6 3338 664) (Block.part data28_7 0 3232))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 3338 664 (by decide +kernel)) (Block.ok.part holds28_7 0 3232 (by decide +kernel)))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.add (Block.part data28_5 3461 540) (Block.part data28_6 0 3338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 3461 540 (by decide +kernel)) (Block.ok.part holds28_6 0 3338 (by decide +kernel)))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_4 3400 602) (Block.part data28_5 0 3461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 3400 602 (by decide +kernel)) (Block.ok.part holds28_5 0 3461 (by decide +kernel)))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_3 3433 569) (Block.part data28_4 0 3400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 3433 569 (by decide +kernel)) (Block.ok.part holds28_4 0 3400 (by decide +kernel)))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_2 3259 743) (Block.part data28_3 0 3433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 3259 743 (by decide +kernel)) (Block.ok.part holds28_3 0 3433 (by decide +kernel)))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_1 3189 813) (Block.part data28_2 0 3259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 3189 813 (by decide +kernel)) (Block.ok.part holds28_2 0 3259 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_0 3562 439) (Block.part data28_1 0 3189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 3562 439 (by decide +kernel)) (Block.ok.part holds28_1 0 3189 (by decide +kernel)))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 3562)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 3562 (by decide +kernel))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_10 3118 645) data27_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 3118 645 (by decide +kernel)) holds27_11)

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_9 2941 822) (Block.part data27_10 0 3118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 2941 822 (by decide +kernel)) (Block.ok.part holds27_10 0 3118 (by decide +kernel)))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_8 2534 1229) (Block.part data27_9 0 2941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 2534 1229 (by decide +kernel)) (Block.ok.part holds27_9 0 2941 (by decide +kernel)))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_7 1961 1802) (Block.part data27_8 0 2534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 1961 1802 (by decide +kernel)) (Block.ok.part holds27_8 0 2534 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_6 1212 2551) (Block.part data27_7 0 1961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 1212 2551 (by decide +kernel)) (Block.ok.part holds27_7 0 1961 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_5 168 3596) (Block.part data27_6 0 1212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 168 3596 (by decide +kernel)) (Block.ok.part holds27_6 0 1212 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_3 2916 847) (Block.add data27_4 (Block.part data27_5 0 168)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 2916 847 (by decide +kernel)) (Block.ok.add holds27_4 (Block.ok.part holds27_5 0 168 (by decide +kernel))))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_2 1773 1990) (Block.part data27_3 0 2916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 1773 1990 (by decide +kernel)) (Block.ok.part holds27_3 0 2916 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_1 801 2962) (Block.part data27_2 0 1773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 801 2962 (by decide +kernel)) (Block.ok.part holds27_2 0 1773 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.add data27_0 (Block.part data27_1 0 801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds27_0 (Block.ok.part holds27_1 0 801 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_8 3450 321) data26_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 3450 321 (by decide +kernel)) holds26_9)
