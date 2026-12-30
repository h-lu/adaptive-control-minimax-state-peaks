module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S021.Data

/-! Terminal root 20. The kernel checks every transition on 163,537 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S021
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

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.part data25_0 1167 1334)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 1167 1334 (by decide +kernel))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1167)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1167 (by decide +kernel))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.part data24_1 887 1900)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_1 887 1900 (by decide +kernel))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 1783 1003) (Block.part data24_1 0 887))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 1783 1003 (by decide +kernel)) (Block.ok.part holds24_1 0 887 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 1783)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 1783 (by decide +kernel))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.part data23_2 1918 1762)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 1918 1762 (by decide +kernel))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.part data23_2 366 1552)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 366 1552 (by decide +kernel))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_1 2198 1481) (Block.part data23_2 0 366))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2198 1481 (by decide +kernel)) (Block.ok.part holds23_2 0 366 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.part data23_1 346 1852)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 346 1852 (by decide +kernel))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2139 1540) (Block.part data23_1 0 346))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2139 1540 (by decide +kernel)) (Block.ok.part holds23_1 0 346 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2139)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2139 (by decide +kernel))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.part data22_5 918 2506)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 918 2506 (by decide +kernel))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_4 2449 975) (Block.part data22_5 0 918))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2449 975 (by decide +kernel)) (Block.ok.part holds22_5 0 918 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.part data22_4 547 1902)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 547 1902 (by decide +kernel))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 1912 1511) (Block.part data22_4 0 547))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1912 1511 (by decide +kernel)) (Block.ok.part holds22_4 0 547 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 3185 239) (Block.part data22_3 0 1912))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3185 239 (by decide +kernel)) (Block.ok.part holds22_3 0 1912 (by decide +kernel)))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.part data22_2 589 2596)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 589 2596 (by decide +kernel))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1367 2057) (Block.part data22_2 0 589))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1367 2057 (by decide +kernel)) (Block.ok.part holds22_2 0 589 (by decide +kernel)))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2275 1148) (Block.part data22_1 0 1367))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2275 1148 (by decide +kernel)) (Block.ok.part holds22_1 0 1367 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2275)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2275 (by decide +kernel))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.part data21_8 1519 2420)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 1519 2420 (by decide +kernel))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_7 2999 939) (Block.part data21_8 0 1519))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2999 939 (by decide +kernel)) (Block.ok.part holds21_8 0 1519 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.part data21_7 780 2219)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_7 780 2219 (by decide +kernel))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_6 2637 1301) (Block.part data21_7 0 780))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2637 1301 (by decide +kernel)) (Block.ok.part holds21_7 0 780 (by decide +kernel)))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.part data21_6 557 2080)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 557 2080 (by decide +kernel))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_5 2283 1655) (Block.part data21_6 0 557))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2283 1655 (by decide +kernel)) (Block.ok.part holds21_6 0 557 (by decide +kernel)))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.part data21_5 54 2229)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 54 2229 (by decide +kernel))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 1786 2152) (Block.part data21_5 0 54))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1786 2152 (by decide +kernel)) (Block.ok.part holds21_5 0 54 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 3465 473) (Block.part data21_4 0 1786))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3465 473 (by decide +kernel)) (Block.ok.part holds21_4 0 1786 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.part data21_3 1032 2433)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 1032 2433 (by decide +kernel))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2391 1547) (Block.part data21_3 0 1032))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2391 1547 (by decide +kernel)) (Block.ok.part holds21_3 0 1032 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3627 311) (Block.part data21_2 0 2391))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3627 311 (by decide +kernel)) (Block.ok.part holds21_2 0 2391 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.part data21_1 1025 2602)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 1025 2602 (by decide +kernel))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2413 1525) (Block.part data21_1 0 1025))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2413 1525 (by decide +kernel)) (Block.ok.part holds21_1 0 1025 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2413)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2413 (by decide +kernel))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.part data20_14 720 3211)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_14 720 3211 (by decide +kernel))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_13 1201 2730) (Block.part data20_14 0 720))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1201 2730 (by decide +kernel)) (Block.ok.part holds20_14 0 720 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_12 1652 2279) (Block.part data20_13 0 1201))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1652 2279 (by decide +kernel)) (Block.ok.part holds20_13 0 1201 (by decide +kernel)))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_11 2073 1858) (Block.part data20_12 0 1652))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2073 1858 (by decide +kernel)) (Block.ok.part holds20_12 0 1652 (by decide +kernel)))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_10 2730 1201) (Block.part data20_11 0 2073))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2730 1201 (by decide +kernel)) (Block.ok.part holds20_11 0 2073 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_9 3344 587) (Block.part data20_10 0 2730))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3344 587 (by decide +kernel)) (Block.ok.part holds20_10 0 2730 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.part data20_9 97 3247)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_9 97 3247 (by decide +kernel))
