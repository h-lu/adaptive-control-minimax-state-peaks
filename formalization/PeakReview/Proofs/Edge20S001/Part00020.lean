module

public import PeakReview.Proofs.Edge20S001.Part00013

/-! Terminal root 20. The kernel checks every transition on 164,648 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_19 855 3044) (Block.part data19_20 0 554))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 855 3044 (by decide +kernel)) (Block.ok.part holds19_20 0 554 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_18 1132 2766) (Block.part data19_19 0 855))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1132 2766 (by decide +kernel)) (Block.ok.part holds19_19 0 855 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_17 1427 2472) (Block.part data19_18 0 1132))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1427 2472 (by decide +kernel)) (Block.ok.part holds19_18 0 1132 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_16 1817 2082) (Block.part data19_17 0 1427))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1817 2082 (by decide +kernel)) (Block.ok.part holds19_17 0 1427 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_15 2135 1763) (Block.part data19_16 0 1817))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2135 1763 (by decide +kernel)) (Block.ok.part holds19_16 0 1817 (by decide +kernel)))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_14 2491 1408) (Block.part data19_15 0 2135))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2491 1408 (by decide +kernel)) (Block.ok.part holds19_15 0 2135 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_13 2905 994) (Block.part data19_14 0 2491))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2905 994 (by decide +kernel)) (Block.ok.part holds19_14 0 2491 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_12 3519 379) (Block.part data19_13 0 2905))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 3519 379 (by decide +kernel)) (Block.ok.part holds19_13 0 2905 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.part data19_12 195 3324)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_12 195 3324 (by decide +kernel))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_11 707 3192) (Block.part data19_12 0 195))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 707 3192 (by decide +kernel)) (Block.ok.part holds19_12 0 195 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_10 1148 2751) (Block.part data19_11 0 707))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1148 2751 (by decide +kernel)) (Block.ok.part holds19_11 0 707 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_9 1669 2229) (Block.part data19_10 0 1148))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 1669 2229 (by decide +kernel)) (Block.ok.part holds19_10 0 1148 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_8 2314 1585) (Block.part data19_9 0 1669))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2314 1585 (by decide +kernel)) (Block.ok.part holds19_9 0 1669 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_7 3175 724) (Block.part data19_8 0 2314))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3175 724 (by decide +kernel)) (Block.ok.part holds19_8 0 2314 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.part data19_7 155 3020)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_7 155 3020 (by decide +kernel))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 865 3033) (Block.part data19_7 0 155))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 865 3033 (by decide +kernel)) (Block.ok.part holds19_7 0 155 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 1630 2269) (Block.part data19_6 0 865))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1630 2269 (by decide +kernel)) (Block.ok.part holds19_6 0 865 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 2510 1389) (Block.part data19_5 0 1630))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2510 1389 (by decide +kernel)) (Block.ok.part holds19_5 0 1630 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 3320 578) (Block.part data19_4 0 2510))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3320 578 (by decide +kernel)) (Block.ok.part holds19_4 0 2510 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.part data19_3 335 2985)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_3 335 2985 (by decide +kernel))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 1312 2587) (Block.part data19_3 0 335))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1312 2587 (by decide +kernel)) (Block.ok.part holds19_3 0 335 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 2172 1727) (Block.part data19_2 0 1312))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2172 1727 (by decide +kernel)) (Block.ok.part holds19_2 0 1312 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2923 975) (Block.part data19_1 0 2172))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2923 975 (by decide +kernel)) (Block.ok.part holds19_1 0 2172 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2923)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2923 (by decide +kernel))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_27 3384 527) data18_28)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3384 527 (by decide +kernel)) holds18_28)

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_26 2887 1023) (Block.part data18_27 0 3384))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2887 1023 (by decide +kernel)) (Block.ok.part holds18_27 0 3384 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_25 2741 1170) (Block.part data18_26 0 2887))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 2741 1170 (by decide +kernel)) (Block.ok.part holds18_26 0 2887 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_24 2631 1280) (Block.part data18_25 0 2741))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 2631 1280 (by decide +kernel)) (Block.ok.part holds18_25 0 2741 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_23 2569 1341) (Block.part data18_24 0 2631))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 2569 1341 (by decide +kernel)) (Block.ok.part holds18_24 0 2631 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_22 2523 1388) (Block.part data18_23 0 2569))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2523 1388 (by decide +kernel)) (Block.ok.part holds18_23 0 2569 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_21 2429 1482) (Block.part data18_22 0 2523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2429 1482 (by decide +kernel)) (Block.ok.part holds18_22 0 2523 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_20 2308 1602) (Block.part data18_21 0 2429))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2308 1602 (by decide +kernel)) (Block.ok.part holds18_21 0 2429 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_19 2187 1724) (Block.part data18_20 0 2308))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 2187 1724 (by decide +kernel)) (Block.ok.part holds18_20 0 2308 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_18 2080 1831) (Block.part data18_19 0 2187))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2080 1831 (by decide +kernel)) (Block.ok.part holds18_19 0 2187 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_17 2135 1775) (Block.part data18_18 0 2080))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2135 1775 (by decide +kernel)) (Block.ok.part holds18_18 0 2080 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_16 2341 1570) (Block.part data18_17 0 2135))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 2341 1570 (by decide +kernel)) (Block.ok.part holds18_17 0 2135 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_15 2683 1228) (Block.part data18_16 0 2341))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2683 1228 (by decide +kernel)) (Block.ok.part holds18_16 0 2341 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_14 2841 1069) (Block.part data18_15 0 2683))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2841 1069 (by decide +kernel)) (Block.ok.part holds18_15 0 2683 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_13 3041 870) (Block.part data18_14 0 2841))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3041 870 (by decide +kernel)) (Block.ok.part holds18_14 0 2841 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_12 3264 647) (Block.part data18_13 0 3041))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3264 647 (by decide +kernel)) (Block.ok.part holds18_13 0 3041 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_11 3296 614) (Block.part data18_12 0 3264))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3296 614 (by decide +kernel)) (Block.ok.part holds18_12 0 3264 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_10 3454 457) (Block.part data18_11 0 3296))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 3454 457 (by decide +kernel)) (Block.ok.part holds18_11 0 3296 (by decide +kernel)))
