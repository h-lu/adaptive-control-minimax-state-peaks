module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Press8.Data

/-! Terminal root 8. The kernel checks every transition on 163,990 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 8 := .inl (by decide)

theorem holds51_0 : Block.ok 8 data51_0 :=
  Block.pass (b := Block.empty) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds50_0 : Block.ok 8 data50_0 :=
  Block.pass (b := data51_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds51_0

theorem holds49_0 : Block.ok 8 data49_0 :=
  Block.pass (b := data50_0) (pressureRule 8 domain) domain
    (by decide +kernel)
    holds50_0

theorem holds48_1 : Block.ok 8 data48_1 :=
  Block.pass (b := (Block.part data49_0 623 868)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds49_0 623 868 (by decide +kernel))

theorem holds48_0 : Block.ok 8 data48_0 :=
  Block.pass (b := (Block.part data49_0 0 623)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds49_0 0 623 (by decide +kernel))

theorem holds47_8 : Block.ok 8 data47_8 :=
  Block.pass (b := (Block.part data48_1 3071 513)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds48_1 3071 513 (by decide +kernel))

theorem holds47_7 : Block.ok 8 data47_7 :=
  Block.pass (b := (Block.part data48_1 2205 866)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds48_1 2205 866 (by decide +kernel))

theorem holds47_6 : Block.ok 8 data47_6 :=
  Block.pass (b := (Block.part data48_1 1614 591)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds48_1 1614 591 (by decide +kernel))

theorem holds47_5 : Block.ok 8 data47_5 :=
  Block.pass (b := (Block.part data48_1 1027 587)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds48_1 1027 587 (by decide +kernel))

theorem holds47_4 : Block.ok 8 data47_4 :=
  Block.pass (b := (Block.part data48_1 159 868)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds48_1 159 868 (by decide +kernel))

theorem holds47_3 : Block.ok 8 data47_3 :=
  Block.pass (b := (Block.add (Block.part data48_0 2754 829) (Block.part data48_1 0 159))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds48_0 2754 829 (by decide +kernel)) (Block.ok.part holds48_1 0 159 (by decide +kernel)))

theorem holds47_2 : Block.ok 8 data47_2 :=
  Block.pass (b := (Block.part data48_0 1998 756)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds48_0 1998 756 (by decide +kernel))

theorem holds47_1 : Block.ok 8 data47_1 :=
  Block.pass (b := (Block.part data48_0 983 1015)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds48_0 983 1015 (by decide +kernel))

theorem holds47_0 : Block.ok 8 data47_0 :=
  Block.pass (b := (Block.part data48_0 0 983)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds48_0 0 983 (by decide +kernel))

theorem holds46_21 : Block.ok 8 data46_21 :=
  Block.pass (b := (Block.part data47_8 3141 923)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_8 3141 923 (by decide +kernel))

theorem holds46_20 : Block.ok 8 data46_20 :=
  Block.pass (b := (Block.part data47_8 1997 1144)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_8 1997 1144 (by decide +kernel))

theorem holds46_19 : Block.ok 8 data46_19 :=
  Block.pass (b := (Block.part data47_8 524 1473)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_8 524 1473 (by decide +kernel))

theorem holds46_18 : Block.ok 8 data46_18 :=
  Block.pass (b := (Block.add (Block.part data47_7 2816 1248) (Block.part data47_8 0 524))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds47_7 2816 1248 (by decide +kernel)) (Block.ok.part holds47_8 0 524 (by decide +kernel)))

theorem holds46_17 : Block.ok 8 data46_17 :=
  Block.pass (b := (Block.part data47_7 776 2040)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_7 776 2040 (by decide +kernel))

theorem holds46_16 : Block.ok 8 data46_16 :=
  Block.pass (b := (Block.add (Block.part data47_6 3191 872) (Block.part data47_7 0 776))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds47_6 3191 872 (by decide +kernel)) (Block.ok.part holds47_7 0 776 (by decide +kernel)))

theorem holds46_15 : Block.ok 8 data46_15 :=
  Block.pass (b := (Block.part data47_6 1964 1227)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_6 1964 1227 (by decide +kernel))

theorem holds46_14 : Block.ok 8 data46_14 :=
  Block.pass (b := (Block.part data47_6 374 1590)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_6 374 1590 (by decide +kernel))

theorem holds46_13 : Block.ok 8 data46_13 :=
  Block.pass (b := (Block.add (Block.part data47_5 2513 1551) (Block.part data47_6 0 374))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds47_5 2513 1551 (by decide +kernel)) (Block.ok.part holds47_6 0 374 (by decide +kernel)))

theorem holds46_12 : Block.ok 8 data46_12 :=
  Block.pass (b := (Block.part data47_5 695 1818)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_5 695 1818 (by decide +kernel))

theorem holds46_11 : Block.ok 8 data46_11 :=
  Block.pass (b := (Block.add (Block.part data47_4 3041 1022) (Block.part data47_5 0 695))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds47_4 3041 1022 (by decide +kernel)) (Block.ok.part holds47_5 0 695 (by decide +kernel)))

theorem holds46_10 : Block.ok 8 data46_10 :=
  Block.pass (b := (Block.part data47_4 1106 1935)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_4 1106 1935 (by decide +kernel))

theorem holds46_9 : Block.ok 8 data46_9 :=
  Block.pass (b := (Block.add (Block.part data47_3 3213 851) (Block.part data47_4 0 1106))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds47_3 3213 851 (by decide +kernel)) (Block.ok.part holds47_4 0 1106 (by decide +kernel)))

theorem holds46_8 : Block.ok 8 data46_8 :=
  Block.pass (b := (Block.part data47_3 1862 1351)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_3 1862 1351 (by decide +kernel))

theorem holds46_7 : Block.ok 8 data46_7 :=
  Block.pass (b := (Block.part data47_3 266 1596)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_3 266 1596 (by decide +kernel))

theorem holds46_6 : Block.ok 8 data46_6 :=
  Block.pass (b := (Block.add (Block.part data47_2 2339 1724) (Block.part data47_3 0 266))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds47_2 2339 1724 (by decide +kernel)) (Block.ok.part holds47_3 0 266 (by decide +kernel)))

theorem holds46_5 : Block.ok 8 data46_5 :=
  Block.pass (b := (Block.part data47_2 738 1601)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_2 738 1601 (by decide +kernel))

theorem holds46_4 : Block.ok 8 data46_4 :=
  Block.pass (b := (Block.add (Block.part data47_1 3407 657) (Block.part data47_2 0 738))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds47_1 3407 657 (by decide +kernel)) (Block.ok.part holds47_2 0 738 (by decide +kernel)))

theorem holds46_3 : Block.ok 8 data46_3 :=
  Block.pass (b := (Block.part data47_1 1797 1610)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_1 1797 1610 (by decide +kernel))

theorem holds46_2 : Block.ok 8 data46_2 :=
  Block.pass (b := (Block.add (Block.part data47_0 3722 341) (Block.part data47_1 0 1797))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds47_0 3722 341 (by decide +kernel)) (Block.ok.part holds47_1 0 1797 (by decide +kernel)))

theorem holds46_1 : Block.ok 8 data46_1 :=
  Block.pass (b := (Block.part data47_0 1493 2229)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_0 1493 2229 (by decide +kernel))

theorem holds46_0 : Block.ok 8 data46_0 :=
  Block.pass (b := (Block.part data47_0 0 1493)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds47_0 0 1493 (by decide +kernel))

theorem holds45_30 : Block.ok 8 data45_30 :=
  Block.pass (b := (Block.part data46_21 2572 1348)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_21 2572 1348 (by decide +kernel))

theorem holds45_29 : Block.ok 8 data45_29 :=
  Block.pass (b := (Block.part data46_21 409 2163)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_21 409 2163 (by decide +kernel))

theorem holds45_28 : Block.ok 8 data45_28 :=
  Block.pass (b := (Block.add (Block.part data46_20 2238 1682) (Block.part data46_21 0 409))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_20 2238 1682 (by decide +kernel)) (Block.ok.part holds46_21 0 409 (by decide +kernel)))

theorem holds45_27 : Block.ok 8 data45_27 :=
  Block.pass (b := (Block.add (Block.part data46_19 3430 490) (Block.part data46_20 0 2238))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_19 3430 490 (by decide +kernel)) (Block.ok.part holds46_20 0 2238 (by decide +kernel)))

theorem holds45_26 : Block.ok 8 data45_26 :=
  Block.pass (b := (Block.part data46_19 531 2899)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds46_19 531 2899 (by decide +kernel))

theorem holds45_25 : Block.ok 8 data45_25 :=
  Block.pass (b := (Block.add (Block.part data46_18 1424 2495) (Block.part data46_19 0 531))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_18 1424 2495 (by decide +kernel)) (Block.ok.part holds46_19 0 531 (by decide +kernel)))

theorem holds45_24 : Block.ok 8 data45_24 :=
  Block.pass (b := (Block.add (Block.part data46_17 2291 1629) (Block.part data46_18 0 1424))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_17 2291 1629 (by decide +kernel)) (Block.ok.part holds46_18 0 1424 (by decide +kernel)))

theorem holds45_23 : Block.ok 8 data45_23 :=
  Block.pass (b := (Block.add (Block.part data46_16 3222 698) (Block.part data46_17 0 2291))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds46_16 3222 698 (by decide +kernel)) (Block.ok.part holds46_17 0 2291 (by decide +kernel)))
