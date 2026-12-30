module

public import PeakReview.Proofs.Edge16S069.Part00068

/-! Terminal root 16. The kernel checks every transition on 167,903 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 1824 2163) (Block.part data17_4 0 2558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1824 2163 (by decide +kernel)) (Block.ok.part holds17_4 0 2558 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1101 2887) (Block.part data17_3 0 1824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1101 2887 (by decide +kernel)) (Block.ok.part holds17_3 0 1824 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 466 3522) (Block.part data17_2 0 1101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 466 3522 (by decide +kernel)) (Block.ok.part holds17_2 0 1101 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 466 (by decide +kernel)))

theorem holds15_31 : Block.ok 16 data15_31 :=
  Block.pass (b := (Block.add (Block.part data16_41 2437 1574) data16_42)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_41 2437 1574 (by decide +kernel)) holds16_42)

theorem holds15_30 : Block.ok 16 data15_30 :=
  Block.pass (b := (Block.add (Block.part data16_40 774 3237) (Block.part data16_41 0 2437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_40 774 3237 (by decide +kernel)) (Block.ok.part holds16_41 0 2437 (by decide +kernel)))

theorem holds15_29 : Block.ok 16 data15_29 :=
  Block.pass (b := (Block.add (Block.part data16_38 3291 720) (Block.add data16_39 (Block.part data16_40 0 774)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_38 3291 720 (by decide +kernel)) (Block.ok.add holds16_39 (Block.ok.part holds16_40 0 774 (by decide +kernel))))

theorem holds15_28 : Block.ok 16 data15_28 :=
  Block.pass (b := (Block.add (Block.part data16_37 1713 2298) (Block.part data16_38 0 3291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_37 1713 2298 (by decide +kernel)) (Block.ok.part holds16_38 0 3291 (by decide +kernel)))

theorem holds15_27 : Block.ok 16 data15_27 :=
  Block.pass (b := (Block.add (Block.part data16_36 42 3969) (Block.part data16_37 0 1713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_36 42 3969 (by decide +kernel)) (Block.ok.part holds16_37 0 1713 (by decide +kernel)))

theorem holds15_26 : Block.ok 16 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_34 2436 1575) (Block.add data16_35 (Block.part data16_36 0 42)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_34 2436 1575 (by decide +kernel)) (Block.ok.add holds16_35 (Block.ok.part holds16_36 0 42 (by decide +kernel))))

theorem holds15_25 : Block.ok 16 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_33 842 3169) (Block.part data16_34 0 2436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_33 842 3169 (by decide +kernel)) (Block.ok.part holds16_34 0 2436 (by decide +kernel)))

theorem holds15_24 : Block.ok 16 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_31 3176 835) (Block.add data16_32 (Block.part data16_33 0 842)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_31 3176 835 (by decide +kernel)) (Block.ok.add holds16_32 (Block.ok.part holds16_33 0 842 (by decide +kernel))))

theorem holds15_23 : Block.ok 16 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_30 1610 2401) (Block.part data16_31 0 3176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 1610 2401 (by decide +kernel)) (Block.ok.part holds16_31 0 3176 (by decide +kernel)))

theorem holds15_22 : Block.ok 16 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_29 80 3931) (Block.part data16_30 0 1610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 80 3931 (by decide +kernel)) (Block.ok.part holds16_30 0 1610 (by decide +kernel)))

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_27 2552 1459) (Block.add data16_28 (Block.part data16_29 0 80)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 2552 1459 (by decide +kernel)) (Block.ok.add holds16_28 (Block.ok.part holds16_29 0 80 (by decide +kernel))))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_26 1062 2949) (Block.part data16_27 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 1062 2949 (by decide +kernel)) (Block.ok.part holds16_27 0 2552 (by decide +kernel)))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_24 3540 471) (Block.add data16_25 (Block.part data16_26 0 1062)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 3540 471 (by decide +kernel)) (Block.ok.add holds16_25 (Block.ok.part holds16_26 0 1062 (by decide +kernel))))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_23 2247 1764) (Block.part data16_24 0 3540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 2247 1764 (by decide +kernel)) (Block.ok.part holds16_24 0 3540 (by decide +kernel)))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_22 940 3071) (Block.part data16_23 0 2247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 940 3071 (by decide +kernel)) (Block.ok.part holds16_23 0 2247 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_20 3700 311) (Block.add data16_21 (Block.part data16_22 0 940)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 3700 311 (by decide +kernel)) (Block.ok.add holds16_21 (Block.ok.part holds16_22 0 940 (by decide +kernel))))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_19 2379 1632) (Block.part data16_20 0 3700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2379 1632 (by decide +kernel)) (Block.ok.part holds16_20 0 3700 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 1172 2839) (Block.part data16_19 0 2379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 1172 2839 (by decide +kernel)) (Block.ok.part holds16_19 0 2379 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_16 3824 187) (Block.add data16_17 (Block.part data16_18 0 1172)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 3824 187 (by decide +kernel)) (Block.ok.add holds16_17 (Block.ok.part holds16_18 0 1172 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 2577 1434) (Block.part data16_16 0 3824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2577 1434 (by decide +kernel)) (Block.ok.part holds16_16 0 3824 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 1493 2518) (Block.part data16_15 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1493 2518 (by decide +kernel)) (Block.ok.part holds16_15 0 2577 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 141 3870) (Block.part data16_14 0 1493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 141 3870 (by decide +kernel)) (Block.ok.part holds16_14 0 1493 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 2850 1161) (Block.add data16_12 (Block.part data16_13 0 141)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2850 1161 (by decide +kernel)) (Block.ok.add holds16_12 (Block.ok.part holds16_13 0 141 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 1621 2390) (Block.part data16_11 0 2850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1621 2390 (by decide +kernel)) (Block.ok.part holds16_11 0 2850 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 491 3520) (Block.part data16_10 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 491 3520 (by decide +kernel)) (Block.ok.part holds16_10 0 1621 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 3155 856) (Block.add data16_8 (Block.part data16_9 0 491)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3155 856 (by decide +kernel)) (Block.ok.add holds16_8 (Block.ok.part holds16_9 0 491 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 1817 2194) (Block.part data16_7 0 3155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 1817 2194 (by decide +kernel)) (Block.ok.part holds16_7 0 3155 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 524 3487) (Block.part data16_6 0 1817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 524 3487 (by decide +kernel)) (Block.ok.part holds16_6 0 1817 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3361 650) (Block.add data16_4 (Block.part data16_5 0 524)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3361 650 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 524 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2140 1871) (Block.part data16_3 0 3361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2140 1871 (by decide +kernel)) (Block.ok.part holds16_3 0 3361 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1060 2951) (Block.part data16_2 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1060 2951 (by decide +kernel)) (Block.ok.part holds16_2 0 2140 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1060 (by decide +kernel)))

theorem holds14_22 : Block.ok 16 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_30 2399 1594) data15_31)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 2399 1594 (by decide +kernel)) holds15_31)

theorem holds14_21 : Block.ok 16 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_29 694 3299) (Block.part data15_30 0 2399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 694 3299 (by decide +kernel)) (Block.ok.part holds15_30 0 2399 (by decide +kernel)))

theorem holds14_20 : Block.ok 16 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_27 3112 881) (Block.add data15_28 (Block.part data15_29 0 694)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 3112 881 (by decide +kernel)) (Block.ok.add holds15_28 (Block.ok.part holds15_29 0 694 (by decide +kernel))))

theorem holds14_19 : Block.ok 16 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_26 1372 2621) (Block.part data15_27 0 3112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 1372 2621 (by decide +kernel)) (Block.ok.part holds15_27 0 3112 (by decide +kernel)))

theorem holds14_18 : Block.ok 16 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_24 3661 333) (Block.add data15_25 (Block.part data15_26 0 1372)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 3661 333 (by decide +kernel)) (Block.ok.add holds15_25 (Block.ok.part holds15_26 0 1372 (by decide +kernel))))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_23 1806 2187) (Block.part data15_24 0 3661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 1806 2187 (by decide +kernel)) (Block.ok.part holds15_24 0 3661 (by decide +kernel)))
