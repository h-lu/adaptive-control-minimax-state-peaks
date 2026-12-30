module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S006.Data

/-! Terminal root 16. The kernel checks every transition on 158,976 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := data27_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := data26_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds26_0

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := data25_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds25_0

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := data24_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds24_0

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.part data23_0 1227 1215)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 1227 1215 (by decide +kernel))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1227)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1227 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 461 1954)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 461 1954 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 1283 1131) (Block.part data22_1 0 461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 1283 1131 (by decide +kernel)) (Block.ok.part holds22_1 0 461 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 1283)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 1283 (by decide +kernel))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.part data21_2 1580 1549)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 1580 1549 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_1 3020 109) (Block.part data21_2 0 1580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3020 109 (by decide +kernel)) (Block.ok.part holds21_2 0 1580 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_1 1483 1537)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 1483 1537 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_0 3112 16) (Block.part data21_1 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3112 16 (by decide +kernel)) (Block.ok.part holds21_1 0 1483 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.part data21_0 1541 1571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 1541 1571 (by decide +kernel))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 1541)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 1541 (by decide +kernel))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.part data20_5 905 2475)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_5 905 2475 (by decide +kernel))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_4 1939 1440) (Block.part data20_5 0 905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1939 1440 (by decide +kernel)) (Block.ok.part holds20_5 0 905 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_3 2945 435) (Block.part data20_4 0 1939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2945 435 (by decide +kernel)) (Block.ok.part holds20_4 0 1939 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.part data20_3 714 2231)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 714 2231 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 1899 1480) (Block.part data20_3 0 714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1899 1480 (by decide +kernel)) (Block.ok.part holds20_3 0 714 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 2999 381) (Block.part data20_2 0 1899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2999 381 (by decide +kernel)) (Block.ok.part holds20_2 0 1899 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.part data20_1 670 2329)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 670 2329 (by decide +kernel))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2081 1298) (Block.part data20_1 0 670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2081 1298 (by decide +kernel)) (Block.ok.part holds20_1 0 670 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2081)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2081 (by decide +kernel))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.part data19_8 113 3577)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_8 113 3577 (by decide +kernel))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_7 321 3368) (Block.part data19_8 0 113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 321 3368 (by decide +kernel)) (Block.ok.part holds19_8 0 113 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 444 3245) (Block.part data19_7 0 321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 444 3245 (by decide +kernel)) (Block.ok.part holds19_7 0 321 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 609 3080) (Block.part data19_6 0 444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 609 3080 (by decide +kernel)) (Block.ok.part holds19_6 0 444 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 1011 2679) (Block.part data19_5 0 609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1011 2679 (by decide +kernel)) (Block.ok.part holds19_5 0 609 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 1585 2104) (Block.part data19_4 0 1011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1585 2104 (by decide +kernel)) (Block.ok.part holds19_4 0 1011 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_2 2294 1395) (Block.part data19_3 0 1585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2294 1395 (by decide +kernel)) (Block.ok.part holds19_3 0 1585 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_1 3312 377) (Block.part data19_2 0 2294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3312 377 (by decide +kernel)) (Block.ok.part holds19_2 0 2294 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.part data19_1 962 2350)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_1 962 2350 (by decide +kernel))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2297 1392) (Block.part data19_1 0 962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2297 1392 (by decide +kernel)) (Block.ok.part holds19_1 0 962 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2297)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2297 (by decide +kernel))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_9 3334 462) data18_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3334 462 (by decide +kernel)) holds18_10)

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_8 2937 860) (Block.part data18_9 0 3334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2937 860 (by decide +kernel)) (Block.ok.part holds18_9 0 3334 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 2655 1141) (Block.part data18_8 0 2937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2655 1141 (by decide +kernel)) (Block.ok.part holds18_8 0 2937 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 2440 1357) (Block.part data18_7 0 2655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 2440 1357 (by decide +kernel)) (Block.ok.part holds18_7 0 2655 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 2247 1549) (Block.part data18_6 0 2440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2247 1549 (by decide +kernel)) (Block.ok.part holds18_6 0 2440 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 2026 1771) (Block.part data18_5 0 2247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2026 1771 (by decide +kernel)) (Block.ok.part holds18_5 0 2247 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 2155 1641) (Block.part data18_4 0 2026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2155 1641 (by decide +kernel)) (Block.ok.part holds18_4 0 2026 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 2294 1503) (Block.part data18_3 0 2155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2294 1503 (by decide +kernel)) (Block.ok.part holds18_3 0 2155 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2790 1006) (Block.part data18_2 0 2294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2790 1006 (by decide +kernel)) (Block.ok.part holds18_2 0 2294 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3202 594) (Block.part data18_1 0 2790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3202 594 (by decide +kernel)) (Block.ok.part holds18_1 0 2790 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3202)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3202 (by decide +kernel))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 3144 639) data17_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3144 639 (by decide +kernel)) holds17_10)
