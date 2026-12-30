module

public import PeakReview.Proofs.Edge20S019.Part00006

/-! Terminal root 20. The kernel checks every transition on 163,000 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S019
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_7 626 3137) (Block.part data19_8 0 703))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 626 3137 (by decide +kernel)) (Block.ok.part holds19_8 0 703 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 636 3127) (Block.part data19_7 0 626))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 636 3127 (by decide +kernel)) (Block.ok.part holds19_7 0 626 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 910 2853) (Block.part data19_6 0 636))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 910 2853 (by decide +kernel)) (Block.ok.part holds19_6 0 636 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 1281 2483) (Block.part data19_5 0 910))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1281 2483 (by decide +kernel)) (Block.ok.part holds19_5 0 910 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 1657 2106) (Block.part data19_4 0 1281))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1657 2106 (by decide +kernel)) (Block.ok.part holds19_4 0 1281 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_2 2047 1716) (Block.part data19_3 0 1657))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2047 1716 (by decide +kernel)) (Block.ok.part holds19_3 0 1657 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_1 2773 990) (Block.part data19_2 0 2047))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2773 990 (by decide +kernel)) (Block.ok.part holds19_2 0 2047 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.part data19_1 234 2539)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_1 234 2539 (by decide +kernel))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 1969 1794) (Block.part data19_1 0 234))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 1969 1794 (by decide +kernel)) (Block.ok.part holds19_1 0 234 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 1969)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 1969 (by decide +kernel))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_13 3342 490) data18_14)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3342 490 (by decide +kernel)) holds18_14)

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_12 3046 786) (Block.part data18_13 0 3342))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3046 786 (by decide +kernel)) (Block.ok.part holds18_13 0 3342 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_11 2591 1241) (Block.part data18_12 0 3046))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2591 1241 (by decide +kernel)) (Block.ok.part holds18_12 0 3046 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_10 1938 1893) (Block.part data18_11 0 2591))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1938 1893 (by decide +kernel)) (Block.ok.part holds18_11 0 2591 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_9 1419 2413) (Block.part data18_10 0 1938))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 1419 2413 (by decide +kernel)) (Block.ok.part holds18_10 0 1938 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_8 915 2917) (Block.part data18_9 0 1419))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 915 2917 (by decide +kernel)) (Block.ok.part holds18_9 0 1419 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 467 3365) (Block.part data18_8 0 915))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 467 3365 (by decide +kernel)) (Block.ok.part holds18_8 0 915 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 60 3772) (Block.part data18_7 0 467))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 60 3772 (by decide +kernel)) (Block.ok.part holds18_7 0 467 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_4 3530 302) (Block.add data18_5 (Block.part data18_6 0 60)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3530 302 (by decide +kernel)) (Block.ok.add holds18_5 (Block.ok.part holds18_6 0 60 (by decide +kernel))))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_3 3355 477) (Block.part data18_4 0 3530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3355 477 (by decide +kernel)) (Block.ok.part holds18_4 0 3530 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_2 3619 213) (Block.part data18_3 0 3355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 3619 213 (by decide +kernel)) (Block.ok.part holds18_3 0 3355 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.part data18_2 371 3248)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_2 371 3248 (by decide +kernel))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 1406 2426) (Block.part data18_2 0 371))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1406 2426 (by decide +kernel)) (Block.ok.part holds18_2 0 371 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2574 1257) (Block.part data18_1 0 1406))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2574 1257 (by decide +kernel)) (Block.ok.part holds18_1 0 1406 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 2574)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 2574 (by decide +kernel))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_13 3513 460) data17_14)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 3513 460 (by decide +kernel)) holds17_14)

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_12 3193 780) (Block.part data17_13 0 3513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3193 780 (by decide +kernel)) (Block.ok.part holds17_13 0 3513 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_11 3029 943) (Block.part data17_12 0 3193))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3029 943 (by decide +kernel)) (Block.ok.part holds17_12 0 3193 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_10 2742 1231) (Block.part data17_11 0 3029))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2742 1231 (by decide +kernel)) (Block.ok.part holds17_11 0 3029 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_9 2420 1553) (Block.part data17_10 0 2742))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 2420 1553 (by decide +kernel)) (Block.ok.part holds17_10 0 2742 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_8 2167 1806) (Block.part data17_9 0 2420))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2167 1806 (by decide +kernel)) (Block.ok.part holds17_9 0 2420 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 1845 2127) (Block.part data17_8 0 2167))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1845 2127 (by decide +kernel)) (Block.ok.part holds17_8 0 2167 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 1581 2392) (Block.part data17_7 0 1845))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1581 2392 (by decide +kernel)) (Block.ok.part holds17_7 0 1845 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 1431 2542) (Block.part data17_6 0 1581))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1431 2542 (by decide +kernel)) (Block.ok.part holds17_6 0 1581 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 1353 2620) (Block.part data17_5 0 1431))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 1353 2620 (by decide +kernel)) (Block.ok.part holds17_5 0 1431 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 1489 2483) (Block.part data17_4 0 1353))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1489 2483 (by decide +kernel)) (Block.ok.part holds17_4 0 1353 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 1961 2012) (Block.part data17_3 0 1489))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1961 2012 (by decide +kernel)) (Block.ok.part holds17_3 0 1489 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 2619 1354) (Block.part data17_2 0 1961))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 2619 1354 (by decide +kernel)) (Block.ok.part holds17_2 0 1961 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3298 674) (Block.part data17_1 0 2619))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3298 674 (by decide +kernel)) (Block.ok.part holds17_1 0 2619 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3298)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3298 (by decide +kernel))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_13 2593 1209) data16_14)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2593 1209 (by decide +kernel)) holds16_14)

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_12 1375 2427) (Block.part data16_13 0 2593))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1375 2427 (by decide +kernel)) (Block.ok.part holds16_13 0 2593 (by decide +kernel)))
