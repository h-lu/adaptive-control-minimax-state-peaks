module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S019.Data

/-! Terminal root 20. The kernel checks every transition on 155,804 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S019
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := data27_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := data26_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds26_0

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := data25_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds25_0

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.part data24_0 2399 1626)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 2399 1626 (by decide +kernel))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2399)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2399 (by decide +kernel))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.part data23_1 2287 1452)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 2287 1452 (by decide +kernel))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.part data23_1 571 1716)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 571 1716 (by decide +kernel))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2318 1421) (Block.part data23_1 0 571))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2318 1421 (by decide +kernel)) (Block.ok.part holds23_1 0 571 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2318)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2318 (by decide +kernel))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.part data22_3 1169 2066)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 1169 2066 (by decide +kernel))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2469 766) (Block.part data22_3 0 1169))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2469 766 (by decide +kernel)) (Block.ok.part holds22_3 0 1169 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.part data22_2 450 2019)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 450 2019 (by decide +kernel))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1704 1531) (Block.part data22_2 0 450))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1704 1531 (by decide +kernel)) (Block.ok.part holds22_2 0 450 (by decide +kernel)))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2401 833) (Block.part data22_1 0 1704))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2401 833 (by decide +kernel)) (Block.ok.part holds22_1 0 1704 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2401)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2401 (by decide +kernel))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.part data21_5 1898 1815)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 1898 1815 (by decide +kernel))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_4 3591 121) (Block.part data21_5 0 1898))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3591 121 (by decide +kernel)) (Block.ok.part holds21_5 0 1898 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.part data21_4 1355 2236)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 1355 2236 (by decide +kernel))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 2788 924) (Block.part data21_4 0 1355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2788 924 (by decide +kernel)) (Block.ok.part holds21_4 0 1355 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.part data21_3 516 2272)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 516 2272 (by decide +kernel))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 1876 1837) (Block.part data21_3 0 516))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1876 1837 (by decide +kernel)) (Block.ok.part holds21_3 0 516 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3224 488) (Block.part data21_2 0 1876))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3224 488 (by decide +kernel)) (Block.ok.part holds21_2 0 1876 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.part data21_1 816 2408)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 816 2408 (by decide +kernel))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 1774 1938) (Block.part data21_1 0 816))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 1774 1938 (by decide +kernel)) (Block.ok.part holds21_1 0 816 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 1774)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 1774 (by decide +kernel))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.part data20_9 1049 2702)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_9 1049 2702 (by decide +kernel))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_8 1844 1906) (Block.part data20_9 0 1049))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1844 1906 (by decide +kernel)) (Block.ok.part holds20_9 0 1049 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_7 2503 1247) (Block.part data20_8 0 1844))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2503 1247 (by decide +kernel)) (Block.ok.part holds20_8 0 1844 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_6 3082 668) (Block.part data20_7 0 2503))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3082 668 (by decide +kernel)) (Block.ok.part holds20_7 0 2503 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_5 3623 127) (Block.part data20_6 0 3082))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3623 127 (by decide +kernel)) (Block.ok.part holds20_6 0 3082 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.part data20_5 267 3356)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_5 267 3356 (by decide +kernel))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 763 2988) (Block.part data20_5 0 267))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 763 2988 (by decide +kernel)) (Block.ok.part holds20_5 0 267 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 1614 2136) (Block.part data20_4 0 763))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1614 2136 (by decide +kernel)) (Block.ok.part holds20_4 0 763 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 2390 1360) (Block.part data20_3 0 1614))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2390 1360 (by decide +kernel)) (Block.ok.part holds20_3 0 1614 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 3227 523) (Block.part data20_2 0 2390))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3227 523 (by decide +kernel)) (Block.ok.part holds20_2 0 2390 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.part data20_1 485 2742)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 485 2742 (by decide +kernel))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 1871 1879) (Block.part data20_1 0 485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 1871 1879 (by decide +kernel)) (Block.ok.part holds20_1 0 485 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 1871)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 1871 (by decide +kernel))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.part data19_12 242 3522)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_12 242 3522 (by decide +kernel))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_11 527 3236) (Block.part data19_12 0 242))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 527 3236 (by decide +kernel)) (Block.ok.part holds19_12 0 242 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_10 659 3104) (Block.part data19_11 0 527))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 659 3104 (by decide +kernel)) (Block.ok.part holds19_11 0 527 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_9 713 3050) (Block.part data19_10 0 659))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 713 3050 (by decide +kernel)) (Block.ok.part holds19_10 0 659 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_8 703 3061) (Block.part data19_9 0 713))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 703 3061 (by decide +kernel)) (Block.ok.part holds19_9 0 713 (by decide +kernel)))
