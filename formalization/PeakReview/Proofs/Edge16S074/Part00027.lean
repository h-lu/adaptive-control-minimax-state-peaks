module

public import PeakReview.Proofs.Edge16S074.Part00020

/-! Terminal root 16. The kernel checks every transition on 165,970 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S074
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 137 3727) (Block.part data20_3 0 80))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 137 3727 (by decide +kernel)) (Block.ok.part holds20_3 0 80 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 114 3750) (Block.part data20_2 0 137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 114 3750 (by decide +kernel)) (Block.ok.part holds20_2 0 137 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 114 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.part data19_24 371 3623)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_24 371 3623 (by decide +kernel))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_23 668 3325) (Block.part data19_24 0 371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 668 3325 (by decide +kernel)) (Block.ok.part holds19_24 0 371 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_22 1033 2961) (Block.part data19_23 0 668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1033 2961 (by decide +kernel)) (Block.ok.part holds19_23 0 668 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_21 1306 2687) (Block.part data19_22 0 1033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1306 2687 (by decide +kernel)) (Block.ok.part holds19_22 0 1033 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_20 1561 2432) (Block.part data19_21 0 1306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1561 2432 (by decide +kernel)) (Block.ok.part holds19_21 0 1306 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_19 1809 2185) (Block.part data19_20 0 1561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1809 2185 (by decide +kernel)) (Block.ok.part holds19_20 0 1561 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_18 2021 1972) (Block.part data19_19 0 1809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2021 1972 (by decide +kernel)) (Block.ok.part holds19_19 0 1809 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_17 2332 1662) (Block.part data19_18 0 2021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2332 1662 (by decide +kernel)) (Block.ok.part holds19_18 0 2021 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_16 2650 1343) (Block.part data19_17 0 2332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2650 1343 (by decide +kernel)) (Block.ok.part holds19_17 0 2332 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_15 3073 920) (Block.part data19_16 0 2650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3073 920 (by decide +kernel)) (Block.ok.part holds19_16 0 2650 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_14 3515 479) (Block.part data19_15 0 3073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3515 479 (by decide +kernel)) (Block.ok.part holds19_15 0 3073 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_13 3912 81) (Block.part data19_14 0 3515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3912 81 (by decide +kernel)) (Block.ok.part holds19_14 0 3515 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.part data19_13 193 3719)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_13 193 3719 (by decide +kernel))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 437 3557) (Block.part data19_13 0 193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 437 3557 (by decide +kernel)) (Block.ok.part holds19_13 0 193 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 726 3267) (Block.part data19_12 0 437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 726 3267 (by decide +kernel)) (Block.ok.part holds19_12 0 437 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 912 3081) (Block.part data19_11 0 726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 912 3081 (by decide +kernel)) (Block.ok.part holds19_11 0 726 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 1130 2864) (Block.part data19_10 0 912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1130 2864 (by decide +kernel)) (Block.ok.part holds19_10 0 912 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 1302 2691) (Block.part data19_9 0 1130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1302 2691 (by decide +kernel)) (Block.ok.part holds19_9 0 1130 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 1373 2621) (Block.part data19_8 0 1302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1373 2621 (by decide +kernel)) (Block.ok.part holds19_8 0 1302 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 1437 2556) (Block.part data19_7 0 1373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1437 2556 (by decide +kernel)) (Block.ok.part holds19_7 0 1373 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 1459 2534) (Block.part data19_6 0 1437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1459 2534 (by decide +kernel)) (Block.ok.part holds19_6 0 1437 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 1341 2653) (Block.part data19_5 0 1459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1341 2653 (by decide +kernel)) (Block.ok.part holds19_5 0 1459 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1075 2918) (Block.part data19_4 0 1341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1075 2918 (by decide +kernel)) (Block.ok.part holds19_4 0 1341 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 725 3269) (Block.part data19_3 0 1075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 725 3269 (by decide +kernel)) (Block.ok.part holds19_3 0 1075 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 416 3577) (Block.part data19_2 0 725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 416 3577 (by decide +kernel)) (Block.ok.part holds19_2 0 725 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 416 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_24 3431 480) data18_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 3431 480 (by decide +kernel)) holds18_25)

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_23 2950 962) (Block.part data18_24 0 3431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2950 962 (by decide +kernel)) (Block.ok.part holds18_24 0 3431 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_22 2500 1411) (Block.part data18_23 0 2950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2500 1411 (by decide +kernel)) (Block.ok.part holds18_23 0 2950 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_21 2004 1908) (Block.part data18_22 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2004 1908 (by decide +kernel)) (Block.ok.part holds18_22 0 2500 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_20 1384 2527) (Block.part data18_21 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1384 2527 (by decide +kernel)) (Block.ok.part holds18_21 0 2004 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_19 914 2998) (Block.part data18_20 0 1384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 914 2998 (by decide +kernel)) (Block.ok.part holds18_20 0 1384 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_18 414 3497) (Block.part data18_19 0 914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 414 3497 (by decide +kernel)) (Block.ok.part holds18_19 0 914 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_16 3889 22) (Block.add data18_17 (Block.part data18_18 0 414)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3889 22 (by decide +kernel)) (Block.ok.add holds18_17 (Block.ok.part holds18_18 0 414 (by decide +kernel))))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_15 3512 400) (Block.part data18_16 0 3889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3512 400 (by decide +kernel)) (Block.ok.part holds18_16 0 3889 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_14 3126 785) (Block.part data18_15 0 3512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 3126 785 (by decide +kernel)) (Block.ok.part holds18_15 0 3512 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_13 2729 1182) (Block.part data18_14 0 3126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2729 1182 (by decide +kernel)) (Block.ok.part holds18_14 0 3126 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_12 2200 1712) (Block.part data18_13 0 2729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2200 1712 (by decide +kernel)) (Block.ok.part holds18_13 0 2729 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_11 1771 2140) (Block.part data18_12 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1771 2140 (by decide +kernel)) (Block.ok.part holds18_12 0 2200 (by decide +kernel)))
