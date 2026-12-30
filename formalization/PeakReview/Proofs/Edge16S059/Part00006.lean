module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S059.Data

/-! Terminal root 16. The kernel checks every transition on 165,266 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S059
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds29_0

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := data27_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := data26_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds26_0

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.part data25_0 2083 1860)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 2083 1860 (by decide +kernel))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 2083)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 2083 (by decide +kernel))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.part data24_1 1107 2263)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 1107 2263 (by decide +kernel))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2452 918) (Block.part data24_1 0 1107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2452 918 (by decide +kernel)) (Block.ok.part holds24_1 0 1107 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2452)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2452 (by decide +kernel))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.part data23_2 1153 2440)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 1153 2440 (by decide +kernel))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 2711 881) (Block.part data23_2 0 1153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2711 881 (by decide +kernel)) (Block.ok.part holds23_2 0 1153 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.part data23_1 586 2125)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 586 2125 (by decide +kernel))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2113 1479) (Block.part data23_1 0 586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2113 1479 (by decide +kernel)) (Block.ok.part holds23_1 0 586 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2113)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2113 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_4 973 2423)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 973 2423 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 1816 1579) (Block.part data22_4 0 973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1816 1579 (by decide +kernel)) (Block.ok.part holds22_4 0 973 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2923 473) (Block.part data22_3 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2923 473 (by decide +kernel)) (Block.ok.part holds22_3 0 1816 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.part data22_2 558 2365)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 558 2365 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1400 1995) (Block.part data22_2 0 558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1400 1995 (by decide +kernel)) (Block.ok.part holds22_2 0 558 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2239 1156) (Block.part data22_1 0 1400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2239 1156 (by decide +kernel)) (Block.ok.part holds22_1 0 1400 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2239)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2239 (by decide +kernel))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.part data21_6 1422 2332)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 1422 2332 (by decide +kernel))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 2875 879) (Block.part data21_6 0 1422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2875 879 (by decide +kernel)) (Block.ok.part holds21_6 0 1422 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.part data21_5 259 2616)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 259 2616 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 1292 2462) (Block.part data21_5 0 259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1292 2462 (by decide +kernel)) (Block.ok.part holds21_5 0 259 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 2516 1238) (Block.part data21_4 0 1292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2516 1238 (by decide +kernel)) (Block.ok.part holds21_4 0 1292 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 3381 373) (Block.part data21_3 0 2516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3381 373 (by decide +kernel)) (Block.ok.part holds21_3 0 2516 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_2 794 2587)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 794 2587 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1763 1991) (Block.part data21_2 0 794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1763 1991 (by decide +kernel)) (Block.ok.part holds21_2 0 794 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2644 1110) (Block.part data21_1 0 1763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2644 1110 (by decide +kernel)) (Block.ok.part holds21_1 0 1763 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2644)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2644 (by decide +kernel))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.part data20_9 879 2954)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_9 879 2954 (by decide +kernel))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_8 1863 1969) (Block.part data20_9 0 879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1863 1969 (by decide +kernel)) (Block.ok.part holds20_9 0 879 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_7 3008 825) (Block.part data20_8 0 1863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 3008 825 (by decide +kernel)) (Block.ok.part holds20_8 0 1863 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.part data20_7 491 2517)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_7 491 2517 (by decide +kernel))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_6 1660 2172) (Block.part data20_7 0 491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1660 2172 (by decide +kernel)) (Block.ok.part holds20_7 0 491 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_5 2929 904) (Block.part data20_6 0 1660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2929 904 (by decide +kernel)) (Block.ok.part holds20_6 0 1660 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.part data20_5 322 2607)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_5 322 2607 (by decide +kernel))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 1393 2439) (Block.part data20_5 0 322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1393 2439 (by decide +kernel)) (Block.ok.part holds20_5 0 322 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 2475 1358) (Block.part data20_4 0 1393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2475 1358 (by decide +kernel)) (Block.ok.part holds20_4 0 1393 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.part data20_3 3 2472)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 3 2472 (by decide +kernel))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 1073 2759) (Block.part data20_3 0 3))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1073 2759 (by decide +kernel)) (Block.ok.part holds20_3 0 3 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1747 2086) (Block.part data20_2 0 1073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1747 2086 (by decide +kernel)) (Block.ok.part holds20_2 0 1073 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2513 1319) (Block.part data20_1 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2513 1319 (by decide +kernel)) (Block.ok.part holds20_1 0 1747 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2513)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2513 (by decide +kernel))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_12 3915 74) data19_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 3915 74 (by decide +kernel)) holds19_13)
