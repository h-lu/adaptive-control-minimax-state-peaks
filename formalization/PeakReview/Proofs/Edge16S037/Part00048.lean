module

public import PeakReview.Proofs.Edge16S037.Part00041

/-! Terminal root 16. The kernel checks every transition on 166,088 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S037
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_14 563 3446) (Block.part data19_15 0 730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 563 3446 (by decide +kernel)) (Block.ok.part holds19_15 0 730 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 416 3593) (Block.part data19_14 0 563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 416 3593 (by decide +kernel)) (Block.ok.part holds19_14 0 563 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 260 3749) (Block.part data19_13 0 416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 260 3749 (by decide +kernel)) (Block.ok.part holds19_13 0 416 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 96 3914) (Block.part data19_12 0 260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 96 3914 (by decide +kernel)) (Block.ok.part holds19_12 0 260 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_9 3950 59) (Block.add data19_10 (Block.part data19_11 0 96)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3950 59 (by decide +kernel)) (Block.ok.add holds19_10 (Block.ok.part holds19_11 0 96 (by decide +kernel))))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_8 3890 119) (Block.part data19_9 0 3950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3890 119 (by decide +kernel)) (Block.ok.part holds19_9 0 3950 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 3795 214) (Block.part data19_8 0 3890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3795 214 (by decide +kernel)) (Block.ok.part holds19_8 0 3890 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 3717 292) (Block.part data19_7 0 3795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3717 292 (by decide +kernel)) (Block.ok.part holds19_7 0 3795 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 3672 338) (Block.part data19_6 0 3717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3672 338 (by decide +kernel)) (Block.ok.part holds19_6 0 3717 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 3564 445) (Block.part data19_5 0 3672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3564 445 (by decide +kernel)) (Block.ok.part holds19_5 0 3672 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 3547 462) (Block.part data19_4 0 3564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3547 462 (by decide +kernel)) (Block.ok.part holds19_4 0 3564 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3583 426) (Block.part data19_3 0 3547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3583 426 (by decide +kernel)) (Block.ok.part holds19_3 0 3547 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3706 303) (Block.part data19_2 0 3583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3706 303 (by decide +kernel)) (Block.ok.part holds19_2 0 3583 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3847 162) (Block.part data19_1 0 3706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3847 162 (by decide +kernel)) (Block.ok.part holds19_1 0 3706 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3847)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3847 (by decide +kernel))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_33 3143 783) data18_34)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 3143 783 (by decide +kernel)) holds18_34)

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_32 2290 1636) (Block.part data18_33 0 3143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 2290 1636 (by decide +kernel)) (Block.ok.part holds18_33 0 3143 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_31 1352 2574) (Block.part data18_32 0 2290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 1352 2574 (by decide +kernel)) (Block.ok.part holds18_32 0 2290 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_30 460 3466) (Block.part data18_31 0 1352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 460 3466 (by decide +kernel)) (Block.ok.part holds18_31 0 1352 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_28 3452 474) (Block.add data18_29 (Block.part data18_30 0 460)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 3452 474 (by decide +kernel)) (Block.ok.add holds18_29 (Block.ok.part holds18_30 0 460 (by decide +kernel))))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_27 2703 1223) (Block.part data18_28 0 3452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 2703 1223 (by decide +kernel)) (Block.ok.part holds18_28 0 3452 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_26 1959 1967) (Block.part data18_27 0 2703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 1959 1967 (by decide +kernel)) (Block.ok.part holds18_27 0 2703 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_25 1196 2730) (Block.part data18_26 0 1959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1196 2730 (by decide +kernel)) (Block.ok.part holds18_26 0 1959 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_24 586 3340) (Block.part data18_25 0 1196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 586 3340 (by decide +kernel)) (Block.ok.part holds18_25 0 1196 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_22 3864 62) (Block.add data18_23 (Block.part data18_24 0 586)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 3864 62 (by decide +kernel)) (Block.ok.add holds18_23 (Block.ok.part holds18_24 0 586 (by decide +kernel))))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_21 3262 664) (Block.part data18_22 0 3864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 3262 664 (by decide +kernel)) (Block.ok.part holds18_22 0 3864 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_20 2739 1187) (Block.part data18_21 0 3262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2739 1187 (by decide +kernel)) (Block.ok.part holds18_21 0 3262 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_19 2141 1785) (Block.part data18_20 0 2739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 2141 1785 (by decide +kernel)) (Block.ok.part holds18_20 0 2739 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_18 1601 2325) (Block.part data18_19 0 2141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1601 2325 (by decide +kernel)) (Block.ok.part holds18_19 0 2141 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_17 1084 2842) (Block.part data18_18 0 1601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1084 2842 (by decide +kernel)) (Block.ok.part holds18_18 0 1601 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_16 436 3490) (Block.part data18_17 0 1084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 436 3490 (by decide +kernel)) (Block.ok.part holds18_17 0 1084 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_14 3768 158) (Block.add data18_15 (Block.part data18_16 0 436)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3768 158 (by decide +kernel)) (Block.ok.add holds18_15 (Block.ok.part holds18_16 0 436 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_13 3084 842) (Block.part data18_14 0 3768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3084 842 (by decide +kernel)) (Block.ok.part holds18_14 0 3768 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_12 2367 1559) (Block.part data18_13 0 3084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2367 1559 (by decide +kernel)) (Block.ok.part holds18_13 0 3084 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_11 1707 2218) (Block.part data18_12 0 2367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1707 2218 (by decide +kernel)) (Block.ok.part holds18_12 0 2367 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 1139 2787) (Block.part data18_11 0 1707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1139 2787 (by decide +kernel)) (Block.ok.part holds18_11 0 1707 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 594 3332) (Block.part data18_10 0 1139))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 594 3332 (by decide +kernel)) (Block.ok.part holds18_10 0 1139 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 29 3897) (Block.part data18_9 0 594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 29 3897 (by decide +kernel)) (Block.ok.part holds18_9 0 594 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 3465 461) (Block.add data18_7 (Block.part data18_8 0 29)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3465 461 (by decide +kernel)) (Block.ok.add holds18_7 (Block.ok.part holds18_8 0 29 (by decide +kernel))))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 2776 1150) (Block.part data18_6 0 3465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2776 1150 (by decide +kernel)) (Block.ok.part holds18_6 0 3465 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 2147 1779) (Block.part data18_5 0 2776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2147 1779 (by decide +kernel)) (Block.ok.part holds18_5 0 2776 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 1658 2268) (Block.part data18_4 0 2147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1658 2268 (by decide +kernel)) (Block.ok.part holds18_4 0 2147 (by decide +kernel)))
