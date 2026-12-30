module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Press22.Data

/-! Terminal root 22. The kernel checks every transition on 168,077 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 22 := .inr (by decide)

theorem holds45_0 : Block.ok 22 data45_0 :=
  Block.pass (b := Block.empty) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds44_0 : Block.ok 22 data44_0 :=
  Block.pass (b := data45_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds45_0

theorem holds43_0 : Block.ok 22 data43_0 :=
  Block.pass (b := data44_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds44_0

theorem holds42_1 : Block.ok 22 data42_1 :=
  Block.pass (b := (Block.part data43_0 837 726)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_0 837 726 (by decide +kernel))

theorem holds42_0 : Block.ok 22 data42_0 :=
  Block.pass (b := (Block.part data43_0 0 837)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_0 0 837 (by decide +kernel))

theorem holds41_2 : Block.ok 22 data41_2 :=
  Block.pass (b := (Block.part data42_1 1013 1053)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_1 1013 1053 (by decide +kernel))

theorem holds41_1 : Block.ok 22 data41_1 :=
  Block.pass (b := (Block.add (Block.part data42_0 1519 547) (Block.part data42_1 0 1013))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_0 1519 547 (by decide +kernel)) (Block.ok.part holds42_1 0 1013 (by decide +kernel)))

theorem holds41_0 : Block.ok 22 data41_0 :=
  Block.pass (b := (Block.part data42_0 0 1519)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_0 0 1519 (by decide +kernel))

theorem holds40_5 : Block.ok 22 data40_5 :=
  Block.pass (b := (Block.part data41_2 2087 1328)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_2 2087 1328 (by decide +kernel))

theorem holds40_4 : Block.ok 22 data40_4 :=
  Block.pass (b := (Block.part data41_2 225 1862)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_2 225 1862 (by decide +kernel))

theorem holds40_3 : Block.ok 22 data40_3 :=
  Block.pass (b := (Block.add (Block.part data41_1 1650 1765) (Block.part data41_2 0 225))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_1 1650 1765 (by decide +kernel)) (Block.ok.part holds41_2 0 225 (by decide +kernel)))

theorem holds40_2 : Block.ok 22 data40_2 :=
  Block.pass (b := (Block.part data41_1 260 1390)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_1 260 1390 (by decide +kernel))

theorem holds40_1 : Block.ok 22 data40_1 :=
  Block.pass (b := (Block.add (Block.part data41_0 1815 1599) (Block.part data41_1 0 260))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_0 1815 1599 (by decide +kernel)) (Block.ok.part holds41_1 0 260 (by decide +kernel)))

theorem holds40_0 : Block.ok 22 data40_0 :=
  Block.pass (b := (Block.part data41_0 0 1815)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_0 0 1815 (by decide +kernel))

theorem holds39_10 : Block.ok 22 data39_10 :=
  Block.pass (b := (Block.part data40_5 2030 1648)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_5 2030 1648 (by decide +kernel))

theorem holds39_9 : Block.ok 22 data39_9 :=
  Block.pass (b := (Block.add (Block.part data40_4 3554 124) (Block.part data40_5 0 2030))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_4 3554 124 (by decide +kernel)) (Block.ok.part holds40_5 0 2030 (by decide +kernel)))

theorem holds39_8 : Block.ok 22 data39_8 :=
  Block.pass (b := (Block.part data40_4 1129 2425)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_4 1129 2425 (by decide +kernel))

theorem holds39_7 : Block.ok 22 data39_7 :=
  Block.pass (b := (Block.add (Block.part data40_3 2256 1422) (Block.part data40_4 0 1129))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_3 2256 1422 (by decide +kernel)) (Block.ok.part holds40_4 0 1129 (by decide +kernel)))

theorem holds39_6 : Block.ok 22 data39_6 :=
  Block.pass (b := (Block.add (Block.part data40_2 3547 131) (Block.part data40_3 0 2256))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_2 3547 131 (by decide +kernel)) (Block.ok.part holds40_3 0 2256 (by decide +kernel)))

theorem holds39_5 : Block.ok 22 data39_5 :=
  Block.pass (b := (Block.part data40_2 1942 1605)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_2 1942 1605 (by decide +kernel))

theorem holds39_4 : Block.ok 22 data39_4 :=
  Block.pass (b := (Block.part data40_2 550 1392)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_2 550 1392 (by decide +kernel))

theorem holds39_3 : Block.ok 22 data39_3 :=
  Block.pass (b := (Block.add (Block.part data40_1 2040 1638) (Block.part data40_2 0 550))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_1 2040 1638 (by decide +kernel)) (Block.ok.part holds40_2 0 550 (by decide +kernel)))

theorem holds39_2 : Block.ok 22 data39_2 :=
  Block.pass (b := (Block.part data40_1 292 1748)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_1 292 1748 (by decide +kernel))

theorem holds39_1 : Block.ok 22 data39_1 :=
  Block.pass (b := (Block.add (Block.part data40_0 1942 1736) (Block.part data40_1 0 292))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_0 1942 1736 (by decide +kernel)) (Block.ok.part holds40_1 0 292 (by decide +kernel)))

theorem holds39_0 : Block.ok 22 data39_0 :=
  Block.pass (b := (Block.part data40_0 0 1942)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_0 0 1942 (by decide +kernel))

theorem holds38_20 : Block.ok 22 data38_20 :=
  Block.pass (b := (Block.part data39_10 1796 2220)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_10 1796 2220 (by decide +kernel))

theorem holds38_19 : Block.ok 22 data38_19 :=
  Block.pass (b := (Block.add (Block.part data39_9 3470 546) (Block.part data39_10 0 1796))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_9 3470 546 (by decide +kernel)) (Block.ok.part holds39_10 0 1796 (by decide +kernel)))

theorem holds38_18 : Block.ok 22 data38_18 :=
  Block.pass (b := (Block.part data39_9 807 2663)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_9 807 2663 (by decide +kernel))

theorem holds38_17 : Block.ok 22 data38_17 :=
  Block.pass (b := (Block.add (Block.part data39_8 1866 2150) (Block.part data39_9 0 807))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_8 1866 2150 (by decide +kernel)) (Block.ok.part holds39_9 0 807 (by decide +kernel)))

theorem holds38_16 : Block.ok 22 data38_16 :=
  Block.pass (b := (Block.add (Block.part data39_7 3215 800) (Block.part data39_8 0 1866))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_7 3215 800 (by decide +kernel)) (Block.ok.part holds39_8 0 1866 (by decide +kernel)))

theorem holds38_15 : Block.ok 22 data38_15 :=
  Block.pass (b := (Block.part data39_7 206 3009)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_7 206 3009 (by decide +kernel))

theorem holds38_14 : Block.ok 22 data38_14 :=
  Block.pass (b := (Block.add (Block.part data39_6 1265 2751) (Block.part data39_7 0 206))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_6 1265 2751 (by decide +kernel)) (Block.ok.part holds39_7 0 206 (by decide +kernel)))

theorem holds38_13 : Block.ok 22 data38_13 :=
  Block.pass (b := (Block.part data39_6 90 1175)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_6 90 1175 (by decide +kernel))

theorem holds38_12 : Block.ok 22 data38_12 :=
  Block.pass (b := (Block.add (Block.part data39_5 2168 1848) (Block.part data39_6 0 90))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_5 2168 1848 (by decide +kernel)) (Block.ok.part holds39_6 0 90 (by decide +kernel)))

theorem holds38_11 : Block.ok 22 data38_11 :=
  Block.pass (b := (Block.part data39_5 321 1847)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_5 321 1847 (by decide +kernel))

theorem holds38_10 : Block.ok 22 data38_10 :=
  Block.pass (b := (Block.add (Block.part data39_4 2747 1269) (Block.part data39_5 0 321))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_4 2747 1269 (by decide +kernel)) (Block.ok.part holds39_5 0 321 (by decide +kernel)))

theorem holds38_9 : Block.ok 22 data38_9 :=
  Block.pass (b := (Block.part data39_4 1441 1306)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_4 1441 1306 (by decide +kernel))

theorem holds38_8 : Block.ok 22 data38_8 :=
  Block.pass (b := (Block.add (Block.part data39_3 3690 325) (Block.part data39_4 0 1441))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_3 3690 325 (by decide +kernel)) (Block.ok.part holds39_4 0 1441 (by decide +kernel)))

theorem holds38_7 : Block.ok 22 data38_7 :=
  Block.pass (b := (Block.part data39_3 1411 2279)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_3 1411 2279 (by decide +kernel))

theorem holds38_6 : Block.ok 22 data38_6 :=
  Block.pass (b := (Block.add (Block.part data39_2 3430 586) (Block.part data39_3 0 1411))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_2 3430 586 (by decide +kernel)) (Block.ok.part holds39_3 0 1411 (by decide +kernel)))

theorem holds38_5 : Block.ok 22 data38_5 :=
  Block.pass (b := (Block.part data39_2 1458 1972)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_2 1458 1972 (by decide +kernel))

theorem holds38_4 : Block.ok 22 data38_4 :=
  Block.pass (b := (Block.add (Block.part data39_1 3610 406) (Block.part data39_2 0 1458))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_1 3610 406 (by decide +kernel)) (Block.ok.part holds39_2 0 1458 (by decide +kernel)))

theorem holds38_3 : Block.ok 22 data38_3 :=
  Block.pass (b := (Block.part data39_1 1387 2223)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_1 1387 2223 (by decide +kernel))

theorem holds38_2 : Block.ok 22 data38_2 :=
  Block.pass (b := (Block.add (Block.part data39_0 3404 611) (Block.part data39_1 0 1387))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_0 3404 611 (by decide +kernel)) (Block.ok.part holds39_1 0 1387 (by decide +kernel)))

theorem holds38_1 : Block.ok 22 data38_1 :=
  Block.pass (b := (Block.part data39_0 1616 1788)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_0 1616 1788 (by decide +kernel))

theorem holds38_0 : Block.ok 22 data38_0 :=
  Block.pass (b := (Block.part data39_0 0 1616)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_0 0 1616 (by decide +kernel))
