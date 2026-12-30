module

public import PeakReview.Proofs.Edge16S101S010.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,871 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_3 2441 1498) (Block.part data10_4 0 673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2441 1498 (by decide +kernel)) (Block.ok.part holds10_4 0 673 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 66 2375)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 66 2375 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 1664 2275) (Block.part data10_3 0 66))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1664 2275 (by decide +kernel)) (Block.ok.part holds10_3 0 66 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 3328 611) (Block.part data10_2 0 1664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3328 611 (by decide +kernel)) (Block.ok.part holds10_2 0 1664 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1270 2058)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1270 2058 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3294 644) (Block.part data10_1 0 1270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3294 644 (by decide +kernel)) (Block.ok.part holds10_1 0 1270 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1704 1590)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1704 1590 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1704)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1704 (by decide +kernel))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.part data9_19 294 3592)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_19 294 3592 (by decide +kernel))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_18 671 3215) (Block.part data9_19 0 294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 671 3215 (by decide +kernel)) (Block.ok.part holds9_19 0 294 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_17 1127 2759) (Block.part data9_18 0 671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 1127 2759 (by decide +kernel)) (Block.ok.part holds9_18 0 671 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_16 1566 2320) (Block.part data9_17 0 1127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 1566 2320 (by decide +kernel)) (Block.ok.part holds9_17 0 1127 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_15 2114 1772) (Block.part data9_16 0 1566))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2114 1772 (by decide +kernel)) (Block.ok.part holds9_16 0 1566 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_14 2725 1161) (Block.part data9_15 0 2114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2725 1161 (by decide +kernel)) (Block.ok.part holds9_15 0 2114 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_13 3445 441) (Block.part data9_14 0 2725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 3445 441 (by decide +kernel)) (Block.ok.part holds9_14 0 2725 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.part data9_13 324 3121)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_13 324 3121 (by decide +kernel))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_12 998 2888) (Block.part data9_13 0 324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 998 2888 (by decide +kernel)) (Block.ok.part holds9_13 0 324 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_11 1971 1915) (Block.part data9_12 0 998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 1971 1915 (by decide +kernel)) (Block.ok.part holds9_12 0 998 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_10 2930 956) (Block.part data9_11 0 1971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 2930 956 (by decide +kernel)) (Block.ok.part holds9_11 0 1971 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_10 76 2854)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 76 2854 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_9 1226 2660) (Block.part data9_10 0 76))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 1226 2660 (by decide +kernel)) (Block.ok.part holds9_10 0 76 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_8 2337 1549) (Block.part data9_9 0 1226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 2337 1549 (by decide +kernel)) (Block.ok.part holds9_9 0 1226 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_7 3482 404) (Block.part data9_8 0 2337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 3482 404 (by decide +kernel)) (Block.ok.part holds9_8 0 2337 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_7 651 2831)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 651 2831 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_6 1514 2372) (Block.part data9_7 0 651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1514 2372 (by decide +kernel)) (Block.ok.part holds9_7 0 651 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_5 2227 1659) (Block.part data9_6 0 1514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2227 1659 (by decide +kernel)) (Block.ok.part holds9_6 0 1514 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 2805 1081) (Block.part data9_5 0 2227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2805 1081 (by decide +kernel)) (Block.ok.part holds9_5 0 2227 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 3503 383) (Block.part data9_4 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3503 383 (by decide +kernel)) (Block.ok.part holds9_4 0 2805 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_3 451 3052)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 451 3052 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 1358 2528) (Block.part data9_3 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1358 2528 (by decide +kernel)) (Block.ok.part holds9_3 0 451 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 2235 1651) (Block.part data9_2 0 1358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2235 1651 (by decide +kernel)) (Block.ok.part holds9_2 0 1358 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 3019 867) (Block.part data9_1 0 2235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3019 867 (by decide +kernel)) (Block.ok.part holds9_1 0 2235 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 3019)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 3019 (by decide +kernel))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_23 3841 158) data8_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 3841 158 (by decide +kernel)) holds8_24)

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_22 3724 276) (Block.part data8_23 0 3841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 3724 276 (by decide +kernel)) (Block.ok.part holds8_23 0 3841 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_21 3795 204) (Block.part data8_22 0 3724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 3795 204 (by decide +kernel)) (Block.ok.part holds8_22 0 3724 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_20 3743 257) (Block.part data8_21 0 3795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 3743 257 (by decide +kernel)) (Block.ok.part holds8_21 0 3795 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_19 3721 278) (Block.part data8_20 0 3743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 3721 278 (by decide +kernel)) (Block.ok.part holds8_20 0 3743 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_18 3790 210) (Block.part data8_19 0 3721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 3790 210 (by decide +kernel)) (Block.ok.part holds8_19 0 3721 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_17 3880 119) (Block.part data8_18 0 3790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 3880 119 (by decide +kernel)) (Block.ok.part holds8_18 0 3790 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.part data8_17 255 3625)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_17 255 3625 (by decide +kernel))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_16 570 3429) (Block.part data8_17 0 255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 570 3429 (by decide +kernel)) (Block.ok.part holds8_17 0 255 (by decide +kernel)))
