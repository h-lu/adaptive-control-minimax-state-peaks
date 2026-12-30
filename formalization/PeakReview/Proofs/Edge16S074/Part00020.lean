module

public import PeakReview.Proofs.Edge16S074.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,130 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S074
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_11 3052 977) (Block.part data21_12 0 1657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3052 977 (by decide +kernel)) (Block.ok.part holds21_12 0 1657 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.part data21_11 474 2578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_11 474 2578 (by decide +kernel))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_10 1491 2538) (Block.part data21_11 0 474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 1491 2538 (by decide +kernel)) (Block.ok.part holds21_11 0 474 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_9 2400 1630) (Block.part data21_10 0 1491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2400 1630 (by decide +kernel)) (Block.ok.part holds21_10 0 1491 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_8 3669 360) (Block.part data21_9 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3669 360 (by decide +kernel)) (Block.ok.part holds21_9 0 2400 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.part data21_8 974 2695)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 974 2695 (by decide +kernel))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_7 2442 1587) (Block.part data21_8 0 974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2442 1587 (by decide +kernel)) (Block.ok.part holds21_8 0 974 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_6 3913 117) (Block.part data21_7 0 2442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3913 117 (by decide +kernel)) (Block.ok.part holds21_7 0 2442 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.part data21_6 1678 2235)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 1678 2235 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_5 3538 491) (Block.part data21_6 0 1678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3538 491 (by decide +kernel)) (Block.ok.part holds21_6 0 1678 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.part data21_5 1439 2099)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 1439 2099 (by decide +kernel))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_4 3400 629) (Block.part data21_5 0 1439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3400 629 (by decide +kernel)) (Block.ok.part holds21_5 0 1439 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.part data21_4 1164 2236)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 1164 2236 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 2827 1203) (Block.part data21_4 0 1164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2827 1203 (by decide +kernel)) (Block.ok.part holds21_4 0 1164 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.part data21_3 735 2092)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 735 2092 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2698 1331) (Block.part data21_3 0 735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2698 1331 (by decide +kernel)) (Block.ok.part holds21_3 0 735 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_2 369 2329)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 369 2329 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1848 2181) (Block.part data21_2 0 369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1848 2181 (by decide +kernel)) (Block.ok.part holds21_2 0 369 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3054 975) (Block.part data21_1 0 1848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3054 975 (by decide +kernel)) (Block.ok.part holds21_1 0 1848 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3054)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3054 (by decide +kernel))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.part data20_20 1130 2734)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_20 1130 2734 (by decide +kernel))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_19 2241 1623) (Block.part data20_20 0 1130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 2241 1623 (by decide +kernel)) (Block.ok.part holds20_20 0 1130 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_18 3382 482) (Block.part data20_19 0 2241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3382 482 (by decide +kernel)) (Block.ok.part holds20_19 0 2241 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.part data20_18 568 2814)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_18 568 2814 (by decide +kernel))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_17 1513 2351) (Block.part data20_18 0 568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 1513 2351 (by decide +kernel)) (Block.ok.part holds20_18 0 568 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_16 2319 1544) (Block.part data20_17 0 1513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2319 1544 (by decide +kernel)) (Block.ok.part holds20_17 0 1513 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_15 2985 879) (Block.part data20_16 0 2319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2985 879 (by decide +kernel)) (Block.ok.part holds20_16 0 2319 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_14 3711 153) (Block.part data20_15 0 2985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3711 153 (by decide +kernel)) (Block.ok.part holds20_15 0 2985 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.part data20_14 542 3169)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_14 542 3169 (by decide +kernel))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 1270 2594) (Block.part data20_14 0 542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1270 2594 (by decide +kernel)) (Block.ok.part holds20_14 0 542 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 1913 1950) (Block.part data20_13 0 1270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1913 1950 (by decide +kernel)) (Block.ok.part holds20_13 0 1270 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 2456 1408) (Block.part data20_12 0 1913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2456 1408 (by decide +kernel)) (Block.ok.part holds20_12 0 1913 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 3068 796) (Block.part data20_11 0 2456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3068 796 (by decide +kernel)) (Block.ok.part holds20_11 0 2456 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 3696 168) (Block.part data20_10 0 3068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3696 168 (by decide +kernel)) (Block.ok.part holds20_10 0 3068 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.part data20_9 584 3112)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_9 584 3112 (by decide +kernel))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 1104 2759) (Block.part data20_9 0 584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1104 2759 (by decide +kernel)) (Block.ok.part holds20_9 0 584 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 1582 2282) (Block.part data20_8 0 1104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1582 2282 (by decide +kernel)) (Block.ok.part holds20_8 0 1104 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 2094 1770) (Block.part data20_7 0 1582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2094 1770 (by decide +kernel)) (Block.ok.part holds20_7 0 1582 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 2631 1233) (Block.part data20_6 0 2094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2631 1233 (by decide +kernel)) (Block.ok.part holds20_6 0 2094 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 3136 727) (Block.part data20_5 0 2631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3136 727 (by decide +kernel)) (Block.ok.part holds20_5 0 2631 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 3616 248) (Block.part data20_4 0 3136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3616 248 (by decide +kernel)) (Block.ok.part holds20_4 0 3136 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.part data20_3 80 3536)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 80 3536 (by decide +kernel))
