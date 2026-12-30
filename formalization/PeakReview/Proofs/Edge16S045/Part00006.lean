module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S045.Data

/-! Terminal root 16. The kernel checks every transition on 163,254 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S045
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds33_0 : Block.ok 16 data33_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds32_0 : Block.ok 16 data32_0 :=
  Block.pass (b := data33_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_0 : Block.ok 16 data31_0 :=
  Block.pass (b := data32_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := data31_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.part data29_0 1046 552)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 1046 552 (by decide +kernel))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 1046)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 1046 (by decide +kernel))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.part data28_1 3369 443)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 3369 443 (by decide +kernel))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.part data28_1 2696 673)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 2696 673 (by decide +kernel))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.part data28_1 1801 895)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 1801 895 (by decide +kernel))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.part data28_1 698 1103)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 698 1103 (by decide +kernel))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_0 3439 373) (Block.part data28_1 0 698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 3439 373 (by decide +kernel)) (Block.ok.part holds28_1 0 698 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 2348 1091)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 2348 1091 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 2348)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 2348 (by decide +kernel))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.part data27_6 1395 2083)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_6 1395 2083 (by decide +kernel))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_5 2327 1150) (Block.part data27_6 0 1395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 2327 1150 (by decide +kernel)) (Block.ok.part holds27_6 0 1395 (by decide +kernel)))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_4 2843 634) (Block.part data27_5 0 2327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 2843 634 (by decide +kernel)) (Block.ok.part holds27_5 0 2327 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.part data27_4 94 2749)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_4 94 2749 (by decide +kernel))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_3 916 2562) (Block.part data27_4 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 916 2562 (by decide +kernel)) (Block.ok.part holds27_4 0 94 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_2 1666 1811) (Block.part data27_3 0 916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 1666 1811 (by decide +kernel)) (Block.ok.part holds27_3 0 916 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 2556 921) (Block.part data27_2 0 1666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 2556 921 (by decide +kernel)) (Block.ok.part holds27_2 0 1666 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 3469 8) (Block.part data27_1 0 2556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3469 8 (by decide +kernel)) (Block.ok.part holds27_1 0 2556 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 3469)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 3469 (by decide +kernel))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.part data26_8 1259 2772)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_8 1259 2772 (by decide +kernel))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_7 2547 1484) (Block.part data26_8 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 2547 1484 (by decide +kernel)) (Block.ok.part holds26_8 0 1259 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_6 3545 486) (Block.part data26_7 0 2547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 3545 486 (by decide +kernel)) (Block.ok.part holds26_7 0 2547 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.part data26_6 172 3373)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_6 172 3373 (by decide +kernel))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_5 997 3034) (Block.part data26_6 0 172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 997 3034 (by decide +kernel)) (Block.ok.part holds26_6 0 172 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_4 2093 1938) (Block.part data26_5 0 997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 2093 1938 (by decide +kernel)) (Block.ok.part holds26_5 0 997 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_3 3522 509) (Block.part data26_4 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 3522 509 (by decide +kernel)) (Block.ok.part holds26_4 0 2093 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.part data26_3 711 2811)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_3 711 2811 (by decide +kernel))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_2 1983 2048) (Block.part data26_3 0 711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 1983 2048 (by decide +kernel)) (Block.ok.part holds26_3 0 711 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_1 3400 631) (Block.part data26_2 0 1983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 3400 631 (by decide +kernel)) (Block.ok.part holds26_2 0 1983 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.part data26_1 843 2557)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 843 2557 (by decide +kernel))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2498 1533) (Block.part data26_1 0 843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2498 1533 (by decide +kernel)) (Block.ok.part holds26_1 0 843 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2498)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2498 (by decide +kernel))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_11 3518 225) data25_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 3518 225 (by decide +kernel)) holds25_12)

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_10 3053 690) (Block.part data25_11 0 3518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 3053 690 (by decide +kernel)) (Block.ok.part holds25_11 0 3518 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_9 2707 1036) (Block.part data25_10 0 3053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 2707 1036 (by decide +kernel)) (Block.ok.part holds25_10 0 3053 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_8 2136 1606) (Block.part data25_9 0 2707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 2136 1606 (by decide +kernel)) (Block.ok.part holds25_9 0 2707 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_7 1611 2132) (Block.part data25_8 0 2136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 1611 2132 (by decide +kernel)) (Block.ok.part holds25_8 0 2136 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_6 1434 2309) (Block.part data25_7 0 1611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 1434 2309 (by decide +kernel)) (Block.ok.part holds25_7 0 1611 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_5 1325 2418) (Block.part data25_6 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1325 2418 (by decide +kernel)) (Block.ok.part holds25_6 0 1434 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_4 1345 2397) (Block.part data25_5 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1345 2397 (by decide +kernel)) (Block.ok.part holds25_5 0 1325 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 1566 2177) (Block.part data25_4 0 1345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 1566 2177 (by decide +kernel)) (Block.ok.part holds25_4 0 1345 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 1875 1868) (Block.part data25_3 0 1566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 1875 1868 (by decide +kernel)) (Block.ok.part holds25_3 0 1566 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2297 1446) (Block.part data25_2 0 1875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2297 1446 (by decide +kernel)) (Block.ok.part holds25_2 0 1875 (by decide +kernel)))
