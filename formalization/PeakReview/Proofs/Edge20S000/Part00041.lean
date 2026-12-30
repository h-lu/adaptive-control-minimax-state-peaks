module

public import PeakReview.Proofs.Edge20S000.Part00034

/-! Terminal root 20. The kernel checks every transition on 166,284 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds13_14 : Block.ok 20 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_16 3185 834) (Block.part data14_17 0 3998))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 3185 834 (by decide +kernel)) (Block.ok.part holds14_17 0 3998 (by decide +kernel)))

theorem holds13_13 : Block.ok 20 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_15 2587 1431) (Block.part data14_16 0 3185))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_15 2587 1431 (by decide +kernel)) (Block.ok.part holds14_16 0 3185 (by decide +kernel)))

theorem holds13_12 : Block.ok 20 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_14 1870 2148) (Block.part data14_15 0 2587))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 1870 2148 (by decide +kernel)) (Block.ok.part holds14_15 0 2587 (by decide +kernel)))

theorem holds13_11 : Block.ok 20 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_13 1219 2800) (Block.part data14_14 0 1870))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1219 2800 (by decide +kernel)) (Block.ok.part holds14_14 0 1870 (by decide +kernel)))

theorem holds13_10 : Block.ok 20 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 415 3603) (Block.part data14_13 0 1219))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 415 3603 (by decide +kernel)) (Block.ok.part holds14_13 0 1219 (by decide +kernel)))

theorem holds13_9 : Block.ok 20 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_10 3552 466) (Block.add data14_11 (Block.part data14_12 0 415)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3552 466 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 415 (by decide +kernel))))

theorem holds13_8 : Block.ok 20 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_9 2666 1353) (Block.part data14_10 0 3552))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 2666 1353 (by decide +kernel)) (Block.ok.part holds14_10 0 3552 (by decide +kernel)))

theorem holds13_7 : Block.ok 20 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_8 1725 2293) (Block.part data14_9 0 2666))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 1725 2293 (by decide +kernel)) (Block.ok.part holds14_9 0 2666 (by decide +kernel)))

theorem holds13_6 : Block.ok 20 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 940 3078) (Block.part data14_8 0 1725))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 940 3078 (by decide +kernel)) (Block.ok.part holds14_8 0 1725 (by decide +kernel)))

theorem holds13_5 : Block.ok 20 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 195 3824) (Block.part data14_7 0 940))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 195 3824 (by decide +kernel)) (Block.ok.part holds14_7 0 940 (by decide +kernel)))

theorem holds13_4 : Block.ok 20 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 3443 575) (Block.add data14_5 (Block.part data14_6 0 195)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 3443 575 (by decide +kernel)) (Block.ok.add holds14_5 (Block.ok.part holds14_6 0 195 (by decide +kernel))))

theorem holds13_3 : Block.ok 20 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 2624 1395) (Block.part data14_4 0 3443))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 2624 1395 (by decide +kernel)) (Block.ok.part holds14_4 0 3443 (by decide +kernel)))

theorem holds13_2 : Block.ok 20 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 1747 2271) (Block.part data14_3 0 2624))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 1747 2271 (by decide +kernel)) (Block.ok.part holds14_3 0 2624 (by decide +kernel)))

theorem holds13_1 : Block.ok 20 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 807 3211) (Block.part data14_2 0 1747))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 807 3211 (by decide +kernel)) (Block.ok.part holds14_2 0 1747 (by decide +kernel)))

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 807 (by decide +kernel)))

theorem holds12_15 : Block.ok 20 data12_15 :=
  Block.pass (b := (Block.add (Block.part data13_17 3418 524) data13_18)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_17 3418 524 (by decide +kernel)) holds13_18)

theorem holds12_14 : Block.ok 20 data12_14 :=
  Block.pass (b := (Block.add (Block.part data13_16 2796 1145) (Block.part data13_17 0 3418))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_16 2796 1145 (by decide +kernel)) (Block.ok.part holds13_17 0 3418 (by decide +kernel)))

theorem holds12_13 : Block.ok 20 data12_13 :=
  Block.pass (b := (Block.add (Block.part data13_15 1989 1953) (Block.part data13_16 0 2796))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_15 1989 1953 (by decide +kernel)) (Block.ok.part holds13_16 0 2796 (by decide +kernel)))

theorem holds12_12 : Block.ok 20 data12_12 :=
  Block.pass (b := (Block.add (Block.part data13_14 1153 2788) (Block.part data13_15 0 1989))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_14 1153 2788 (by decide +kernel)) (Block.ok.part holds13_15 0 1989 (by decide +kernel)))

theorem holds12_11 : Block.ok 20 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_13 564 3378) (Block.part data13_14 0 1153))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 564 3378 (by decide +kernel)) (Block.ok.part holds13_14 0 1153 (by decide +kernel)))

theorem holds12_10 : Block.ok 20 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_11 3769 172) (Block.add data13_12 (Block.part data13_13 0 564)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 3769 172 (by decide +kernel)) (Block.ok.add holds13_12 (Block.ok.part holds13_13 0 564 (by decide +kernel))))

theorem holds12_9 : Block.ok 20 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_10 3042 900) (Block.part data13_11 0 3769))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 3042 900 (by decide +kernel)) (Block.ok.part holds13_11 0 3769 (by decide +kernel)))

theorem holds12_8 : Block.ok 20 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_9 2152 1789) (Block.part data13_10 0 3042))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 2152 1789 (by decide +kernel)) (Block.ok.part holds13_10 0 3042 (by decide +kernel)))

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 1309 2633) (Block.part data13_9 0 2152))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 1309 2633 (by decide +kernel)) (Block.ok.part holds13_9 0 2152 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 591 3350) (Block.part data13_8 0 1309))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 591 3350 (by decide +kernel)) (Block.ok.part holds13_8 0 1309 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_5 3850 92) (Block.add data13_6 (Block.part data13_7 0 591)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 3850 92 (by decide +kernel)) (Block.ok.add holds13_6 (Block.ok.part holds13_7 0 591 (by decide +kernel))))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_4 3146 795) (Block.part data13_5 0 3850))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3146 795 (by decide +kernel)) (Block.ok.part holds13_5 0 3850 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2362 1580) (Block.part data13_4 0 3146))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2362 1580 (by decide +kernel)) (Block.ok.part holds13_4 0 3146 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1541 2400) (Block.part data13_3 0 2362))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1541 2400 (by decide +kernel)) (Block.ok.part holds13_3 0 2362 (by decide +kernel)))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 695 3247) (Block.part data13_2 0 1541))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 695 3247 (by decide +kernel)) (Block.ok.part holds13_2 0 1541 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 695))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 695 (by decide +kernel)))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_14 3594 363) data12_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 3594 363 (by decide +kernel)) holds12_15)

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_13 3376 581) (Block.part data12_14 0 3594))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 3376 581 (by decide +kernel)) (Block.ok.part holds12_14 0 3594 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_12 3138 818) (Block.part data12_13 0 3376))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 3138 818 (by decide +kernel)) (Block.ok.part holds12_13 0 3376 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_11 2854 1103) (Block.part data12_12 0 3138))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 2854 1103 (by decide +kernel)) (Block.ok.part holds12_12 0 3138 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_10 2482 1475) (Block.part data12_11 0 2854))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 2482 1475 (by decide +kernel)) (Block.ok.part holds12_11 0 2854 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 2139 1817) (Block.part data12_10 0 2482))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 2139 1817 (by decide +kernel)) (Block.ok.part holds12_10 0 2482 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_8 1801 2156) (Block.part data12_9 0 2139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1801 2156 (by decide +kernel)) (Block.ok.part holds12_9 0 2139 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_7 1549 2408) (Block.part data12_8 0 1801))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1549 2408 (by decide +kernel)) (Block.ok.part holds12_8 0 1801 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_6 1352 2604) (Block.part data12_7 0 1549))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1352 2604 (by decide +kernel)) (Block.ok.part holds12_7 0 1549 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 1114 2843) (Block.part data12_6 0 1352))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 1114 2843 (by decide +kernel)) (Block.ok.part holds12_6 0 1352 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 1068 2889) (Block.part data12_5 0 1114))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1068 2889 (by decide +kernel)) (Block.ok.part holds12_5 0 1114 (by decide +kernel)))
