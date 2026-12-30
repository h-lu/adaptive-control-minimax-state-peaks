module

public import PeakReview.Proofs.Edge16S084.Part00083

/-! Terminal root 16. The kernel checks every transition on 164,874 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1562 (by decide +kernel)))

theorem holds15_30 : Block.ok 16 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_42 2147 1845) data16_43)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_42 2147 1845 (by decide +kernel)) holds16_43)

theorem holds15_29 : Block.ok 16 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_41 337 3656) (Block.part data16_42 0 2147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_41 337 3656 (by decide +kernel)) (Block.ok.part holds16_42 0 2147 (by decide +kernel)))

theorem holds15_28 : Block.ok 16 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_39 2490 1502) (Block.add data16_40 (Block.part data16_41 0 337)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_39 2490 1502 (by decide +kernel)) (Block.ok.add holds16_40 (Block.ok.part holds16_41 0 337 (by decide +kernel))))

theorem holds15_27 : Block.ok 16 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_38 486 3507) (Block.part data16_39 0 2490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 486 3507 (by decide +kernel)) (Block.ok.part holds16_39 0 2490 (by decide +kernel)))

theorem holds15_26 : Block.ok 16 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_36 2582 1410) (Block.add data16_37 (Block.part data16_38 0 486)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 2582 1410 (by decide +kernel)) (Block.ok.add holds16_37 (Block.ok.part holds16_38 0 486 (by decide +kernel))))

theorem holds15_25 : Block.ok 16 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_35 704 3289) (Block.part data16_36 0 2582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_35 704 3289 (by decide +kernel)) (Block.ok.part holds16_36 0 2582 (by decide +kernel)))

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_33 2851 1141) (Block.add data16_34 (Block.part data16_35 0 704)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 2851 1141 (by decide +kernel)) (Block.ok.add holds16_34 (Block.ok.part holds16_35 0 704 (by decide +kernel))))

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_32 926 3067) (Block.part data16_33 0 2851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_32 926 3067 (by decide +kernel)) (Block.ok.part holds16_33 0 2851 (by decide +kernel)))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_30 3056 936) (Block.add data16_31 (Block.part data16_32 0 926)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 3056 936 (by decide +kernel)) (Block.ok.add holds16_31 (Block.ok.part holds16_32 0 926 (by decide +kernel))))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_29 1205 2788) (Block.part data16_30 0 3056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 1205 2788 (by decide +kernel)) (Block.ok.part holds16_30 0 3056 (by decide +kernel)))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_27 3410 582) (Block.add data16_28 (Block.part data16_29 0 1205)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 3410 582 (by decide +kernel)) (Block.ok.add holds16_28 (Block.ok.part holds16_29 0 1205 (by decide +kernel))))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_26 1599 2394) (Block.part data16_27 0 3410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 1599 2394 (by decide +kernel)) (Block.ok.part holds16_27 0 3410 (by decide +kernel)))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_24 3972 20) (Block.add data16_25 (Block.part data16_26 0 1599)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 3972 20 (by decide +kernel)) (Block.ok.add holds16_25 (Block.ok.part holds16_26 0 1599 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_23 2330 1663) (Block.part data16_24 0 3972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 2330 1663 (by decide +kernel)) (Block.ok.part holds16_24 0 3972 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_22 732 3260) (Block.part data16_23 0 2330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 732 3260 (by decide +kernel)) (Block.ok.part holds16_23 0 2330 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_20 3000 993) (Block.add data16_21 (Block.part data16_22 0 732)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 3000 993 (by decide +kernel)) (Block.ok.add holds16_21 (Block.ok.part holds16_22 0 732 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_19 1456 2536) (Block.part data16_20 0 3000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 1456 2536 (by decide +kernel)) (Block.ok.part holds16_20 0 3000 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 3831 162) (Block.add data16_18 (Block.part data16_19 0 1456)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 3831 162 (by decide +kernel)) (Block.ok.add holds16_18 (Block.ok.part holds16_19 0 1456 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 2340 1652) (Block.part data16_17 0 3831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 2340 1652 (by decide +kernel)) (Block.ok.part holds16_17 0 3831 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 787 3205) (Block.part data16_16 0 2340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 787 3205 (by decide +kernel)) (Block.ok.part holds16_16 0 2340 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 3264 728) (Block.add data16_14 (Block.part data16_15 0 787)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 3264 728 (by decide +kernel)) (Block.ok.add holds16_14 (Block.ok.part holds16_15 0 787 (by decide +kernel))))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 1797 2195) (Block.part data16_13 0 3264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 1797 2195 (by decide +kernel)) (Block.ok.part holds16_13 0 3264 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 206 3787) (Block.part data16_12 0 1797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 206 3787 (by decide +kernel)) (Block.ok.part holds16_12 0 1797 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 2699 1293) (Block.add data16_10 (Block.part data16_11 0 206)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 2699 1293 (by decide +kernel)) (Block.ok.add holds16_10 (Block.ok.part holds16_11 0 206 (by decide +kernel))))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 1037 2956) (Block.part data16_9 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1037 2956 (by decide +kernel)) (Block.ok.part holds16_9 0 2699 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 3613 379) (Block.add data16_7 (Block.part data16_8 0 1037)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3613 379 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 1037 (by decide +kernel))))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 2121 1872) (Block.part data16_6 0 3613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2121 1872 (by decide +kernel)) (Block.ok.part holds16_6 0 3613 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 790 3202) (Block.part data16_5 0 2121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 790 3202 (by decide +kernel)) (Block.ok.part holds16_5 0 2121 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3226 767) (Block.add data16_3 (Block.part data16_4 0 790)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3226 767 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 790 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1616 2376) (Block.part data16_2 0 3226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1616 2376 (by decide +kernel)) (Block.ok.part holds16_2 0 3226 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1616 (by decide +kernel)))

theorem holds14_20 : Block.ok 16 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_29 1999 1910) data15_30)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 1999 1910 (by decide +kernel)) holds15_30)

theorem holds14_19 : Block.ok 16 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_28 129 3780) (Block.part data15_29 0 1999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 129 3780 (by decide +kernel)) (Block.ok.part holds15_29 0 1999 (by decide +kernel)))

theorem holds14_18 : Block.ok 16 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_26 2101 1808) (Block.add data15_27 (Block.part data15_28 0 129)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 2101 1808 (by decide +kernel)) (Block.ok.add holds15_27 (Block.ok.part holds15_28 0 129 (by decide +kernel))))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_25 102 3807) (Block.part data15_26 0 2101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 102 3807 (by decide +kernel)) (Block.ok.part holds15_26 0 2101 (by decide +kernel)))

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_23 2209 1700) (Block.add data15_24 (Block.part data15_25 0 102)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 2209 1700 (by decide +kernel)) (Block.ok.add holds15_24 (Block.ok.part holds15_25 0 102 (by decide +kernel))))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_22 275 3634) (Block.part data15_23 0 2209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 275 3634 (by decide +kernel)) (Block.ok.part holds15_23 0 2209 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_20 2247 1662) (Block.add data15_21 (Block.part data15_22 0 275)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 2247 1662 (by decide +kernel)) (Block.ok.add holds15_21 (Block.ok.part holds15_22 0 275 (by decide +kernel))))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_19 301 3608) (Block.part data15_20 0 2247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 301 3608 (by decide +kernel)) (Block.ok.part holds15_20 0 2247 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_17 2413 1496) (Block.add data15_18 (Block.part data15_19 0 301)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 2413 1496 (by decide +kernel)) (Block.ok.add holds15_18 (Block.ok.part holds15_19 0 301 (by decide +kernel))))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_16 552 3357) (Block.part data15_17 0 2413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 552 3357 (by decide +kernel)) (Block.ok.part holds15_17 0 2413 (by decide +kernel)))
