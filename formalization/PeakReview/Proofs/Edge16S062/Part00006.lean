module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S062.Data

/-! Terminal root 16. The kernel checks every transition on 161,648 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S062
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := data25_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds25_0

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := data24_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds24_0

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.part data23_0 1478 2195)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 1478 2195 (by decide +kernel))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1478)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1478 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 460 2265)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 460 2265 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 1374 1350) (Block.part data22_1 0 460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 1374 1350 (by decide +kernel)) (Block.ok.part holds22_1 0 460 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 1374)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 1374 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_2 735 2072)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 735 2072 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1307 1500) (Block.part data21_2 0 735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1307 1500 (by decide +kernel)) (Block.ok.part holds21_2 0 735 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 1959 848) (Block.part data21_1 0 1307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 1959 848 (by decide +kernel)) (Block.ok.part holds21_1 0 1307 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 1959)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 1959 (by decide +kernel))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.part data20_3 1152 2573)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 1152 2573 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 2351 1374) (Block.part data20_3 0 1152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2351 1374 (by decide +kernel)) (Block.ok.part holds20_3 0 1152 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 3581 144) (Block.part data20_2 0 2351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3581 144 (by decide +kernel)) (Block.ok.part holds20_2 0 2351 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.part data20_1 1098 2483)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 1098 2483 (by decide +kernel))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2139 1585) (Block.part data20_1 0 1098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2139 1585 (by decide +kernel)) (Block.ok.part holds20_1 0 1098 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2139)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2139 (by decide +kernel))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.part data19_5 566 3154)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_5 566 3154 (by decide +kernel))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 1246 2474) (Block.part data19_5 0 566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1246 2474 (by decide +kernel)) (Block.ok.part holds19_5 0 566 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 1752 1967) (Block.part data19_4 0 1246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1752 1967 (by decide +kernel)) (Block.ok.part holds19_4 0 1246 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 2236 1484) (Block.part data19_3 0 1752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2236 1484 (by decide +kernel)) (Block.ok.part holds19_3 0 1752 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 2602 1118) (Block.part data19_2 0 2236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2602 1118 (by decide +kernel)) (Block.ok.part holds19_2 0 2236 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2848 871) (Block.part data19_1 0 2602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2848 871 (by decide +kernel)) (Block.ok.part holds19_1 0 2602 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2848)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2848 (by decide +kernel))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.part data18_6 682 3316)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_6 682 3316 (by decide +kernel))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 1202 2795) (Block.part data18_6 0 682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1202 2795 (by decide +kernel)) (Block.ok.part holds18_6 0 682 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 1728 2269) (Block.part data18_5 0 1202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 1728 2269 (by decide +kernel)) (Block.ok.part holds18_5 0 1202 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 2208 1790) (Block.part data18_4 0 1728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2208 1790 (by decide +kernel)) (Block.ok.part holds18_4 0 1728 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 2643 1354) (Block.part data18_3 0 2208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2643 1354 (by decide +kernel)) (Block.ok.part holds18_3 0 2208 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2993 1004) (Block.part data18_2 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2993 1004 (by decide +kernel)) (Block.ok.part holds18_2 0 2643 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3362 635) (Block.part data18_1 0 2993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3362 635 (by decide +kernel)) (Block.ok.part holds18_1 0 2993 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3362)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3362 (by decide +kernel))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_6 2787 821) data17_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2787 821 (by decide +kernel)) holds17_7)

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 2178 1430) (Block.part data17_6 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2178 1430 (by decide +kernel)) (Block.ok.part holds17_6 0 2787 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 1797 1811) (Block.part data17_5 0 2178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1797 1811 (by decide +kernel)) (Block.ok.part holds17_5 0 2178 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 1390 2218) (Block.part data17_4 0 1797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1390 2218 (by decide +kernel)) (Block.ok.part holds17_4 0 1797 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1001 2607) (Block.part data17_3 0 1390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1001 2607 (by decide +kernel)) (Block.ok.part holds17_3 0 1390 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 450 3158) (Block.part data17_2 0 1001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 450 3158 (by decide +kernel)) (Block.ok.part holds17_2 0 1001 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 450 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 3227 676) data16_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3227 676 (by decide +kernel)) holds16_6)

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 2598 1306) (Block.part data16_5 0 3227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 2598 1306 (by decide +kernel)) (Block.ok.part holds16_5 0 3227 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1936 1967) (Block.part data16_4 0 2598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1936 1967 (by decide +kernel)) (Block.ok.part holds16_4 0 2598 (by decide +kernel)))
