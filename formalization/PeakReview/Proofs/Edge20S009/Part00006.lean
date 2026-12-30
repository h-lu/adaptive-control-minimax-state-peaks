module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S009.Data

/-! Terminal root 20. The kernel checks every transition on 162,898 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds33_0 : Block.ok 20 data33_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds32_0 : Block.ok 20 data32_0 :=
  Block.pass (b := data33_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_0 : Block.ok 20 data31_0 :=
  Block.pass (b := data32_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_0 : Block.ok 20 data30_0 :=
  Block.pass (b := data31_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_0 : Block.ok 20 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds30_0

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_1 : Block.ok 20 data27_1 :=
  Block.pass (b := (Block.part data28_0 1063 1875)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 1063 1875 (by decide +kernel))

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 1063)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 1063 (by decide +kernel))

theorem holds26_2 : Block.ok 20 data26_2 :=
  Block.pass (b := (Block.part data27_1 581 1999)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 581 1999 (by decide +kernel))

theorem holds26_1 : Block.ok 20 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 1107 1473) (Block.part data27_1 0 581))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 1107 1473 (by decide +kernel)) (Block.ok.part holds27_1 0 581 (by decide +kernel)))

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1107)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1107 (by decide +kernel))

theorem holds25_4 : Block.ok 20 data25_4 :=
  Block.pass (b := (Block.part data26_2 1654 2040)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 1654 2040 (by decide +kernel))

theorem holds25_3 : Block.ok 20 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_1 2889 804) (Block.part data26_2 0 1654))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 2889 804 (by decide +kernel)) (Block.ok.part holds26_2 0 1654 (by decide +kernel)))

theorem holds25_2 : Block.ok 20 data25_2 :=
  Block.pass (b := (Block.part data26_1 395 2494)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 395 2494 (by decide +kernel))

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2348 1345) (Block.part data26_1 0 395))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2348 1345 (by decide +kernel)) (Block.ok.part holds26_1 0 395 (by decide +kernel)))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2348)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2348 (by decide +kernel))

theorem holds24_8 : Block.ok 20 data24_8 :=
  Block.pass (b := (Block.part data25_4 1815 2203)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_4 1815 2203 (by decide +kernel))

theorem holds24_7 : Block.ok 20 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_3 3540 478) (Block.part data25_4 0 1815))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 3540 478 (by decide +kernel)) (Block.ok.part holds25_4 0 1815 (by decide +kernel)))

theorem holds24_6 : Block.ok 20 data24_6 :=
  Block.pass (b := (Block.part data25_3 1042 2498)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_3 1042 2498 (by decide +kernel))

theorem holds24_5 : Block.ok 20 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_2 2375 1642) (Block.part data25_3 0 1042))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2375 1642 (by decide +kernel)) (Block.ok.part holds25_3 0 1042 (by decide +kernel)))

theorem holds24_4 : Block.ok 20 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_1 3892 126) (Block.part data25_2 0 2375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 3892 126 (by decide +kernel)) (Block.ok.part holds25_2 0 2375 (by decide +kernel)))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.part data25_1 1835 2057)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 1835 2057 (by decide +kernel))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_0 3957 60) (Block.part data25_1 0 1835))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3957 60 (by decide +kernel)) (Block.ok.part holds25_1 0 1835 (by decide +kernel)))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.part data25_0 1920 2037)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 1920 2037 (by decide +kernel))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1920)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1920 (by decide +kernel))

theorem holds23_12 : Block.ok 20 data23_12 :=
  Block.pass (b := (Block.part data24_8 565 3069)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_8 565 3069 (by decide +kernel))

theorem holds23_11 : Block.ok 20 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_7 1639 1995) (Block.part data24_8 0 565))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 1639 1995 (by decide +kernel)) (Block.ok.part holds24_8 0 565 (by decide +kernel)))

theorem holds23_10 : Block.ok 20 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_6 2708 925) (Block.part data24_7 0 1639))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 2708 925 (by decide +kernel)) (Block.ok.part holds24_7 0 1639 (by decide +kernel)))

theorem holds23_9 : Block.ok 20 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_5 3050 584) (Block.part data24_6 0 2708))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 3050 584 (by decide +kernel)) (Block.ok.part holds24_6 0 2708 (by decide +kernel)))

theorem holds23_8 : Block.ok 20 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_4 3439 194) (Block.part data24_5 0 3050))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 3439 194 (by decide +kernel)) (Block.ok.part holds24_5 0 3050 (by decide +kernel)))

theorem holds23_7 : Block.ok 20 data23_7 :=
  Block.pass (b := (Block.part data24_4 749 2690)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_4 749 2690 (by decide +kernel))

theorem holds23_6 : Block.ok 20 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_3 1938 1696) (Block.part data24_4 0 749))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1938 1696 (by decide +kernel)) (Block.ok.part holds24_4 0 749 (by decide +kernel)))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.part data24_3 44 1894)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_3 44 1894 (by decide +kernel))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 1516 2117) (Block.part data24_3 0 44))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1516 2117 (by decide +kernel)) (Block.ok.part holds24_3 0 44 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_1 2868 766) (Block.part data24_2 0 1516))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 2868 766 (by decide +kernel)) (Block.ok.part holds24_2 0 1516 (by decide +kernel)))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.part data24_1 752 2116)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 752 2116 (by decide +kernel))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 1982 1651) (Block.part data24_1 0 752))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 1982 1651 (by decide +kernel)) (Block.ok.part holds24_1 0 752 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1982)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1982 (by decide +kernel))

theorem holds22_16 : Block.ok 20 data22_16 :=
  Block.pass (b := (Block.part data23_12 416 3440)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_12 416 3440 (by decide +kernel))

theorem holds22_15 : Block.ok 20 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_11 1116 2739) (Block.part data23_12 0 416))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1116 2739 (by decide +kernel)) (Block.ok.part holds23_12 0 416 (by decide +kernel)))

theorem holds22_14 : Block.ok 20 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_10 2150 1706) (Block.part data23_11 0 1116))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2150 1706 (by decide +kernel)) (Block.ok.part holds23_11 0 1116 (by decide +kernel)))

theorem holds22_13 : Block.ok 20 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_9 2698 1157) (Block.part data23_10 0 2150))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 2698 1157 (by decide +kernel)) (Block.ok.part holds23_10 0 2150 (by decide +kernel)))

theorem holds22_12 : Block.ok 20 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_8 2902 954) (Block.part data23_9 0 2698))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2902 954 (by decide +kernel)) (Block.ok.part holds23_9 0 2698 (by decide +kernel)))

theorem holds22_11 : Block.ok 20 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_7 3160 695) (Block.part data23_8 0 2902))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 3160 695 (by decide +kernel)) (Block.ok.part holds23_8 0 2902 (by decide +kernel)))

theorem holds22_10 : Block.ok 20 data22_10 :=
  Block.pass (b := (Block.part data23_7 106 3054)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_7 106 3054 (by decide +kernel))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_6 1467 2389) (Block.part data23_7 0 106))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1467 2389 (by decide +kernel)) (Block.ok.part holds23_7 0 106 (by decide +kernel)))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_5 2953 902) (Block.part data23_6 0 1467))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2953 902 (by decide +kernel)) (Block.ok.part holds23_6 0 1467 (by decide +kernel)))
