module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S005.Data

/-! Terminal root 20. The kernel checks every transition on 157,610 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds34_0 : Block.ok 20 data34_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds33_0 : Block.ok 20 data33_0 :=
  Block.pass (b := data34_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds34_0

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

theorem holds27_2 : Block.ok 20 data27_2 :=
  Block.pass (b := (Block.part data28_0 1524 387)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 1524 387 (by decide +kernel))

theorem holds27_1 : Block.ok 20 data27_1 :=
  Block.pass (b := (Block.part data28_0 1004 520)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 1004 520 (by decide +kernel))

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 1004)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 1004 (by decide +kernel))

theorem holds26_4 : Block.ok 20 data26_4 :=
  Block.pass (b := (Block.part data27_2 875 1845)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 875 1845 (by decide +kernel))

theorem holds26_3 : Block.ok 20 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_1 1769 951) (Block.part data27_2 0 875))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 1769 951 (by decide +kernel)) (Block.ok.part holds27_2 0 875 (by decide +kernel)))

theorem holds26_2 : Block.ok 20 data26_2 :=
  Block.pass (b := (Block.part data27_1 29 1740)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 29 1740 (by decide +kernel))

theorem holds26_1 : Block.ok 20 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 1309 1410) (Block.part data27_1 0 29))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 1309 1410 (by decide +kernel)) (Block.ok.part holds27_1 0 29 (by decide +kernel)))

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1309)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1309 (by decide +kernel))

theorem holds25_6 : Block.ok 20 data25_6 :=
  Block.pass (b := (Block.part data26_4 463 3004)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_4 463 3004 (by decide +kernel))

theorem holds25_5 : Block.ok 20 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_3 1067 2400) (Block.part data26_4 0 463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 1067 2400 (by decide +kernel)) (Block.ok.part holds26_4 0 463 (by decide +kernel)))

theorem holds25_4 : Block.ok 20 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_2 1701 1766) (Block.part data26_3 0 1067))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 1701 1766 (by decide +kernel)) (Block.ok.part holds26_3 0 1067 (by decide +kernel)))

theorem holds25_3 : Block.ok 20 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_1 2840 627) (Block.part data26_2 0 1701))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 2840 627 (by decide +kernel)) (Block.ok.part holds26_2 0 1701 (by decide +kernel)))

theorem holds25_2 : Block.ok 20 data25_2 :=
  Block.pass (b := (Block.part data26_1 733 2107)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_1 733 2107 (by decide +kernel))

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 1842 1624) (Block.part data26_1 0 733))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 1842 1624 (by decide +kernel)) (Block.ok.part holds26_1 0 733 (by decide +kernel)))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1842)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1842 (by decide +kernel))

theorem holds24_8 : Block.ok 20 data24_8 :=
  Block.pass (b := (Block.part data25_6 127 3461)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_6 127 3461 (by decide +kernel))

theorem holds24_7 : Block.ok 20 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_5 306 3281) (Block.part data25_6 0 127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 306 3281 (by decide +kernel)) (Block.ok.part holds25_6 0 127 (by decide +kernel)))

theorem holds24_6 : Block.ok 20 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_4 791 2796) (Block.part data25_5 0 306))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 791 2796 (by decide +kernel)) (Block.ok.part holds25_5 0 306 (by decide +kernel)))

theorem holds24_5 : Block.ok 20 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_3 1539 2048) (Block.part data25_4 0 791))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 1539 2048 (by decide +kernel)) (Block.ok.part holds25_4 0 791 (by decide +kernel)))

theorem holds24_4 : Block.ok 20 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_2 2616 971) (Block.part data25_3 0 1539))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2616 971 (by decide +kernel)) (Block.ok.part holds25_3 0 1539 (by decide +kernel)))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_1 3570 17) (Block.part data25_2 0 2616))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 3570 17 (by decide +kernel)) (Block.ok.part holds25_2 0 2616 (by decide +kernel)))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.part data25_1 517 3053)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_1 517 3053 (by decide +kernel))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 1722 1865) (Block.part data25_1 0 517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 1722 1865 (by decide +kernel)) (Block.ok.part holds25_1 0 517 (by decide +kernel)))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1722)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1722 (by decide +kernel))

theorem holds23_9 : Block.ok 20 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_7 3490 127) data24_8)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 3490 127 (by decide +kernel)) holds24_8)

theorem holds23_8 : Block.ok 20 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_6 3322 295) (Block.part data24_7 0 3490))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 3322 295 (by decide +kernel)) (Block.ok.part holds24_7 0 3490 (by decide +kernel)))

theorem holds23_7 : Block.ok 20 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_5 3468 149) (Block.part data24_6 0 3322))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 3468 149 (by decide +kernel)) (Block.ok.part holds24_6 0 3322 (by decide +kernel)))

theorem holds23_6 : Block.ok 20 data23_6 :=
  Block.pass (b := (Block.part data24_5 216 3252)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_5 216 3252 (by decide +kernel))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 728 2890) (Block.part data24_5 0 216))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 728 2890 (by decide +kernel)) (Block.ok.part holds24_5 0 216 (by decide +kernel)))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 1345 2272) (Block.part data24_4 0 728))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1345 2272 (by decide +kernel)) (Block.ok.part holds24_4 0 728 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 1332 2285) (Block.part data24_3 0 1345))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1332 2285 (by decide +kernel)) (Block.ok.part holds24_3 0 1345 (by decide +kernel)))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 1375 2242) (Block.part data24_2 0 1332))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1375 2242 (by decide +kernel)) (Block.ok.part holds24_2 0 1332 (by decide +kernel)))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2047 1570) (Block.part data24_1 0 1375))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2047 1570 (by decide +kernel)) (Block.ok.part holds24_1 0 1375 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2047)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2047 (by decide +kernel))

theorem holds22_11 : Block.ok 20 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_8 3938 17) data23_9)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 3938 17 (by decide +kernel)) holds23_9)

theorem holds22_10 : Block.ok 20 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_7 3887 68) (Block.part data23_8 0 3938))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 3887 68 (by decide +kernel)) (Block.ok.part holds23_8 0 3938 (by decide +kernel)))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.part data23_7 30 3857)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_7 30 3857 (by decide +kernel))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 364 3590) (Block.part data23_7 0 30))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 364 3590 (by decide +kernel)) (Block.ok.part holds23_7 0 30 (by decide +kernel)))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 937 3018) (Block.part data23_6 0 364))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 937 3018 (by decide +kernel)) (Block.ok.part holds23_6 0 364 (by decide +kernel)))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 1789 2166) (Block.part data23_5 0 937))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1789 2166 (by decide +kernel)) (Block.ok.part holds23_5 0 937 (by decide +kernel)))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 2720 1234) (Block.part data23_4 0 1789))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2720 1234 (by decide +kernel)) (Block.ok.part holds23_4 0 1789 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 3103 852) (Block.part data23_3 0 2720))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3103 852 (by decide +kernel)) (Block.ok.part holds23_3 0 2720 (by decide +kernel)))
