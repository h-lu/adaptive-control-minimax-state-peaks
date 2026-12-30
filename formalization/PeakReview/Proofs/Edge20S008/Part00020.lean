module

public import PeakReview.Proofs.Edge20S008.Part00013

/-! Terminal root 20. The kernel checks every transition on 167,280 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_11 2504 1406) (Block.part data21_12 0 1762))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2504 1406 (by decide +kernel)) (Block.ok.part holds21_12 0 1762 (by decide +kernel)))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_10 3554 355) (Block.part data21_11 0 2504))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3554 355 (by decide +kernel)) (Block.ok.part holds21_11 0 2504 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.part data21_10 973 2581)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 973 2581 (by decide +kernel))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_9 2199 1711) (Block.part data21_10 0 973))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2199 1711 (by decide +kernel)) (Block.ok.part holds21_10 0 973 (by decide +kernel)))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_8 3398 511) (Block.part data21_9 0 2199))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3398 511 (by decide +kernel)) (Block.ok.part holds21_9 0 2199 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.part data21_8 718 2680)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 718 2680 (by decide +kernel))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_7 2125 1785) (Block.part data21_8 0 718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2125 1785 (by decide +kernel)) (Block.ok.part holds21_8 0 718 (by decide +kernel)))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_6 3454 456) (Block.part data21_7 0 2125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3454 456 (by decide +kernel)) (Block.ok.part holds21_7 0 2125 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.part data21_6 846 2608)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 846 2608 (by decide +kernel))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 2145 1764) (Block.part data21_6 0 846))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2145 1764 (by decide +kernel)) (Block.ok.part holds21_6 0 846 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 3294 616) (Block.part data21_5 0 2145))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3294 616 (by decide +kernel)) (Block.ok.part holds21_5 0 2145 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.part data21_4 685 2609)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 685 2609 (by decide +kernel))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 1706 2204) (Block.part data21_4 0 685))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1706 2204 (by decide +kernel)) (Block.ok.part holds21_4 0 685 (by decide +kernel)))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2771 1138) (Block.part data21_3 0 1706))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2771 1138 (by decide +kernel)) (Block.ok.part holds21_3 0 1706 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.part data21_2 77 2694)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 77 2694 (by decide +kernel))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1469 2441) (Block.part data21_2 0 77))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1469 2441 (by decide +kernel)) (Block.ok.part holds21_2 0 77 (by decide +kernel)))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2604 1305) (Block.part data21_1 0 1469))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2604 1305 (by decide +kernel)) (Block.ok.part holds21_1 0 1469 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2604)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2604 (by decide +kernel))

theorem holds19_38 : Block.ok 20 data19_38 :=
  Block.pass (b := (Block.part data20_30 39 3982)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_30 39 3982 (by decide +kernel))

theorem holds19_37 : Block.ok 20 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_29 267 3753) (Block.part data20_30 0 39))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 267 3753 (by decide +kernel)) (Block.ok.part holds20_30 0 39 (by decide +kernel)))

theorem holds19_36 : Block.ok 20 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_28 486 3534) (Block.part data20_29 0 267))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 486 3534 (by decide +kernel)) (Block.ok.part holds20_29 0 267 (by decide +kernel)))

theorem holds19_35 : Block.ok 20 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_27 815 3206) (Block.part data20_28 0 486))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 815 3206 (by decide +kernel)) (Block.ok.part holds20_28 0 486 (by decide +kernel)))

theorem holds19_34 : Block.ok 20 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_26 1245 2775) (Block.part data20_27 0 815))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 1245 2775 (by decide +kernel)) (Block.ok.part holds20_27 0 815 (by decide +kernel)))

theorem holds19_33 : Block.ok 20 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_25 1745 2275) (Block.part data20_26 0 1245))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 1745 2275 (by decide +kernel)) (Block.ok.part holds20_26 0 1245 (by decide +kernel)))

theorem holds19_32 : Block.ok 20 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_24 2155 1866) (Block.part data20_25 0 1745))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 2155 1866 (by decide +kernel)) (Block.ok.part holds20_25 0 1745 (by decide +kernel)))

theorem holds19_31 : Block.ok 20 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_23 2632 1388) (Block.part data20_24 0 2155))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 2632 1388 (by decide +kernel)) (Block.ok.part holds20_24 0 2155 (by decide +kernel)))

theorem holds19_30 : Block.ok 20 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_22 2999 1021) (Block.part data20_23 0 2632))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 2999 1021 (by decide +kernel)) (Block.ok.part holds20_23 0 2632 (by decide +kernel)))

theorem holds19_29 : Block.ok 20 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_21 3385 635) (Block.part data20_22 0 2999))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 3385 635 (by decide +kernel)) (Block.ok.part holds20_22 0 2999 (by decide +kernel)))

theorem holds19_28 : Block.ok 20 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_20 3787 234) (Block.part data20_21 0 3385))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3787 234 (by decide +kernel)) (Block.ok.part holds20_21 0 3385 (by decide +kernel)))

theorem holds19_27 : Block.ok 20 data19_27 :=
  Block.pass (b := (Block.part data20_20 325 3462)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_20 325 3462 (by decide +kernel))

theorem holds19_26 : Block.ok 20 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_19 918 3102) (Block.part data20_20 0 325))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 918 3102 (by decide +kernel)) (Block.ok.part holds20_20 0 325 (by decide +kernel)))

theorem holds19_25 : Block.ok 20 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_18 1481 2539) (Block.part data20_19 0 918))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 1481 2539 (by decide +kernel)) (Block.ok.part holds20_19 0 918 (by decide +kernel)))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_17 1950 2071) (Block.part data20_18 0 1481))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 1950 2071 (by decide +kernel)) (Block.ok.part holds20_18 0 1481 (by decide +kernel)))

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_16 2610 1410) (Block.part data20_17 0 1950))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2610 1410 (by decide +kernel)) (Block.ok.part holds20_17 0 1950 (by decide +kernel)))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_15 3390 630) (Block.part data20_16 0 2610))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3390 630 (by decide +kernel)) (Block.ok.part holds20_16 0 2610 (by decide +kernel)))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.part data20_15 198 3192)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_15 198 3192 (by decide +kernel))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_14 1103 2917) (Block.part data20_15 0 198))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1103 2917 (by decide +kernel)) (Block.ok.part holds20_15 0 198 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_13 2184 1837) (Block.part data20_14 0 1103))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2184 1837 (by decide +kernel)) (Block.ok.part holds20_14 0 1103 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_12 3215 805) (Block.part data20_13 0 2184))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3215 805 (by decide +kernel)) (Block.ok.part holds20_13 0 2184 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.part data20_12 452 2763)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_12 452 2763 (by decide +kernel))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_11 1873 2147) (Block.part data20_12 0 452))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1873 2147 (by decide +kernel)) (Block.ok.part holds20_12 0 452 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_10 3254 767) (Block.part data20_11 0 1873))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3254 767 (by decide +kernel)) (Block.ok.part holds20_11 0 1873 (by decide +kernel)))
