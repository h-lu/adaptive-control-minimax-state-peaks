module

public import PeakReview.Proofs.Edge16S090.Part00083

/-! Terminal root 16. The kernel checks every transition on 164,722 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_21 1074 2946) (Block.part data16_22 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 1074 2946 (by decide +kernel)) (Block.ok.part holds16_22 0 2643 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_19 3616 404) (Block.add data16_20 (Block.part data16_21 0 1074)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 3616 404 (by decide +kernel)) (Block.ok.add holds16_20 (Block.ok.part holds16_21 0 1074 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 2181 1839) (Block.part data16_19 0 3616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2181 1839 (by decide +kernel)) (Block.ok.part holds16_19 0 3616 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 753 3267) (Block.part data16_18 0 2181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 753 3267 (by decide +kernel)) (Block.ok.part holds16_18 0 2181 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 3425 595) (Block.add data16_16 (Block.part data16_17 0 753)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3425 595 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 753 (by decide +kernel))))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 2224 1796) (Block.part data16_15 0 3425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2224 1796 (by decide +kernel)) (Block.ok.part holds16_15 0 3425 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 875 3145) (Block.part data16_14 0 2224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 875 3145 (by decide +kernel)) (Block.ok.part holds16_14 0 2224 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 3523 497) (Block.add data16_12 (Block.part data16_13 0 875)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 3523 497 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 875 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 2290 1730) (Block.part data16_11 0 3523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 2290 1730 (by decide +kernel)) (Block.ok.part holds16_11 0 3523 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 1123 2897) (Block.part data16_10 0 2290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1123 2897 (by decide +kernel)) (Block.ok.part holds16_10 0 2290 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 3836 184) (Block.add data16_8 (Block.part data16_9 0 1123)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3836 184 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 1123 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 2571 1449) (Block.part data16_7 0 3836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2571 1449 (by decide +kernel)) (Block.ok.part holds16_7 0 3836 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 1190 2830) (Block.part data16_6 0 2571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 1190 2830 (by decide +kernel)) (Block.ok.part holds16_6 0 2571 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3990 30) (Block.add data16_4 (Block.part data16_5 0 1190)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3990 30 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 1190 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2789 1231) (Block.part data16_3 0 3990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2789 1231 (by decide +kernel)) (Block.ok.part holds16_3 0 3990 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1517 2503) (Block.part data16_2 0 2789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1517 2503 (by decide +kernel)) (Block.ok.part holds16_2 0 2789 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1517 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 2507 1420) data15_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 2507 1420 (by decide +kernel)) holds15_17)

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 1131 2795) (Block.part data15_16 0 2507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 1131 2795 (by decide +kernel)) (Block.ok.part holds15_16 0 2507 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 3621 306) (Block.add data15_14 (Block.part data15_15 0 1131)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 3621 306 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 1131 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 2222 1704) (Block.part data15_13 0 3621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 2222 1704 (by decide +kernel)) (Block.ok.part holds15_13 0 3621 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 796 3131) (Block.part data15_12 0 2222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 796 3131 (by decide +kernel)) (Block.ok.part holds15_12 0 2222 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 3105 821) (Block.add data15_10 (Block.part data15_11 0 796)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 3105 821 (by decide +kernel)) (Block.ok.add holds15_10 (Block.ok.part holds15_11 0 796 (by decide +kernel))))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 1512 2415) (Block.part data15_9 0 3105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1512 2415 (by decide +kernel)) (Block.ok.part holds15_9 0 3105 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 3858 68) (Block.add data15_7 (Block.part data15_8 0 1512)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3858 68 (by decide +kernel)) (Block.ok.add holds15_7 (Block.ok.part holds15_8 0 1512 (by decide +kernel))))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 2247 1680) (Block.part data15_6 0 3858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2247 1680 (by decide +kernel)) (Block.ok.part holds15_6 0 3858 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 690 3237) (Block.part data15_5 0 2247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 690 3237 (by decide +kernel)) (Block.ok.part holds15_5 0 2247 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3121 806) (Block.add data15_3 (Block.part data15_4 0 690)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3121 806 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 690 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1554 2373) (Block.part data15_2 0 3121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1554 2373 (by decide +kernel)) (Block.ok.part holds15_2 0 3121 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1554 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 2734 1237) data14_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 2734 1237 (by decide +kernel)) holds14_12)

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 1527 2443) (Block.part data14_11 0 2734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 1527 2443 (by decide +kernel)) (Block.ok.part holds14_11 0 2734 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 254 3717) (Block.part data14_10 0 1527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 254 3717 (by decide +kernel)) (Block.ok.part holds14_10 0 1527 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 2979 991) (Block.add data14_8 (Block.part data14_9 0 254)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 2979 991 (by decide +kernel)) (Block.ok.add holds14_8 (Block.ok.part holds14_9 0 254 (by decide +kernel))))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 1827 2144) (Block.part data14_7 0 2979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 1827 2144 (by decide +kernel)) (Block.ok.part holds14_7 0 2979 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 684 3286) (Block.part data14_6 0 1827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 684 3286 (by decide +kernel)) (Block.ok.part holds14_6 0 1827 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3497 474) (Block.add data14_4 (Block.part data14_5 0 684)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3497 474 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 684 (by decide +kernel))))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2322 1648) (Block.part data14_3 0 3497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2322 1648 (by decide +kernel)) (Block.ok.part holds14_3 0 3497 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1159 2812) (Block.part data14_2 0 2322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1159 2812 (by decide +kernel)) (Block.ok.part holds14_2 0 2322 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1159 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_8 3549 356) data13_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3549 356 (by decide +kernel)) holds13_9)

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_7 3228 678) (Block.part data13_8 0 3549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 3228 678 (by decide +kernel)) (Block.ok.part holds13_8 0 3549 (by decide +kernel)))
