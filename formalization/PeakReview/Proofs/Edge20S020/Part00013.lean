module

public import PeakReview.Proofs.Edge20S020.Part00006

/-! Terminal root 20. The kernel checks every transition on 162,781 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.part data19_14 335 3483)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_14 335 3483 (by decide +kernel))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_13 593 3225) (Block.part data19_14 0 335))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 593 3225 (by decide +kernel)) (Block.ok.part holds19_14 0 335 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_12 1055 2763) (Block.part data19_13 0 593))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1055 2763 (by decide +kernel)) (Block.ok.part holds19_13 0 593 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_11 1438 2380) (Block.part data19_12 0 1055))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1438 2380 (by decide +kernel)) (Block.ok.part holds19_12 0 1055 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_10 1895 1923) (Block.part data19_11 0 1438))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1895 1923 (by decide +kernel)) (Block.ok.part holds19_11 0 1438 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_9 2258 1560) (Block.part data19_10 0 1895))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2258 1560 (by decide +kernel)) (Block.ok.part holds19_10 0 1895 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_8 2545 1273) (Block.part data19_9 0 2258))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2545 1273 (by decide +kernel)) (Block.ok.part holds19_9 0 2258 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_7 2851 966) (Block.part data19_8 0 2545))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2851 966 (by decide +kernel)) (Block.ok.part holds19_8 0 2545 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 3127 691) (Block.part data19_7 0 2851))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3127 691 (by decide +kernel)) (Block.ok.part holds19_7 0 2851 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 3404 414) (Block.part data19_6 0 3127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3404 414 (by decide +kernel)) (Block.ok.part holds19_6 0 3127 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 3737 81) (Block.part data19_5 0 3404))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3737 81 (by decide +kernel)) (Block.ok.part holds19_5 0 3404 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.part data19_4 191 3546)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_4 191 3546 (by decide +kernel))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 557 3261) (Block.part data19_4 0 191))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 557 3261 (by decide +kernel)) (Block.ok.part holds19_4 0 191 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 1103 2715) (Block.part data19_3 0 557))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1103 2715 (by decide +kernel)) (Block.ok.part holds19_3 0 557 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 1748 2070) (Block.part data19_2 0 1103))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1748 2070 (by decide +kernel)) (Block.ok.part holds19_2 0 1103 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2520 1297) (Block.part data19_1 0 1748))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2520 1297 (by decide +kernel)) (Block.ok.part holds19_1 0 1748 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2520)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2520 (by decide +kernel))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.part data18_16 304 3608)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_16 304 3608 (by decide +kernel))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_15 339 3572) (Block.part data18_16 0 304))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 339 3572 (by decide +kernel)) (Block.ok.part holds18_16 0 304 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_14 437 3475) (Block.part data18_15 0 339))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 437 3475 (by decide +kernel)) (Block.ok.part holds18_15 0 339 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_13 454 3457) (Block.part data18_14 0 437))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 454 3457 (by decide +kernel)) (Block.ok.part holds18_14 0 437 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_12 573 3339) (Block.part data18_13 0 454))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 573 3339 (by decide +kernel)) (Block.ok.part holds18_13 0 454 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_11 636 3275) (Block.part data18_12 0 573))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 636 3275 (by decide +kernel)) (Block.ok.part holds18_12 0 573 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_10 696 3215) (Block.part data18_11 0 636))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 696 3215 (by decide +kernel)) (Block.ok.part holds18_11 0 636 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_9 557 3355) (Block.part data18_10 0 696))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 557 3355 (by decide +kernel)) (Block.ok.part holds18_10 0 696 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_8 519 3392) (Block.part data18_9 0 557))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 519 3392 (by decide +kernel)) (Block.ok.part holds18_9 0 557 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_7 581 3331) (Block.part data18_8 0 519))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 581 3331 (by decide +kernel)) (Block.ok.part holds18_8 0 519 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 738 3173) (Block.part data18_7 0 581))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 738 3173 (by decide +kernel)) (Block.ok.part holds18_7 0 581 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 807 3104) (Block.part data18_6 0 738))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 807 3104 (by decide +kernel)) (Block.ok.part holds18_6 0 738 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 929 2983) (Block.part data18_5 0 807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 929 2983 (by decide +kernel)) (Block.ok.part holds18_5 0 807 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 1267 2644) (Block.part data18_4 0 929))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1267 2644 (by decide +kernel)) (Block.ok.part holds18_4 0 929 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 1636 2276) (Block.part data18_3 0 1267))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1636 2276 (by decide +kernel)) (Block.ok.part holds18_3 0 1267 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2244 1667) (Block.part data18_2 0 1636))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2244 1667 (by decide +kernel)) (Block.ok.part holds18_2 0 1636 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2962 949) (Block.part data18_1 0 2244))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2962 949 (by decide +kernel)) (Block.ok.part holds18_1 0 2244 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 2962)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 2962 (by decide +kernel))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_16 3324 490) data17_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3324 490 (by decide +kernel)) holds17_17)

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_15 2630 1184) (Block.part data17_16 0 3324))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2630 1184 (by decide +kernel)) (Block.ok.part holds17_16 0 3324 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_14 1952 1862) (Block.part data17_15 0 2630))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1952 1862 (by decide +kernel)) (Block.ok.part holds17_15 0 2630 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_13 1218 2596) (Block.part data17_14 0 1952))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1218 2596 (by decide +kernel)) (Block.ok.part holds17_14 0 1952 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 613 3201) (Block.part data17_13 0 1218))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 613 3201 (by decide +kernel)) (Block.ok.part holds17_13 0 1218 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_10 3750 64) (Block.add data17_11 (Block.part data17_12 0 613)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 3750 64 (by decide +kernel)) (Block.ok.add holds17_11 (Block.ok.part holds17_12 0 613 (by decide +kernel))))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_9 3126 688) (Block.part data17_10 0 3750))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3126 688 (by decide +kernel)) (Block.ok.part holds17_10 0 3750 (by decide +kernel)))
