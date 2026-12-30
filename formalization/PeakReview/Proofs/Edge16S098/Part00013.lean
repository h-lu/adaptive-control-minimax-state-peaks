module

public import PeakReview.Proofs.Edge16S098.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,570 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S098
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_22 : Block.ok 16 data26_22 :=
  Block.pass (b := (Block.add (Block.part data27_14 890 3128) (Block.part data27_15 0 345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 890 3128 (by decide +kernel)) (Block.ok.part holds27_15 0 345 (by decide +kernel)))

theorem holds26_21 : Block.ok 16 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_13 2028 1990) (Block.part data27_14 0 890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 2028 1990 (by decide +kernel)) (Block.ok.part holds27_14 0 890 (by decide +kernel)))

theorem holds26_20 : Block.ok 16 data26_20 :=
  Block.pass (b := (Block.add (Block.part data27_12 3103 915) (Block.part data27_13 0 2028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_12 3103 915 (by decide +kernel)) (Block.ok.part holds27_13 0 2028 (by decide +kernel)))

theorem holds26_19 : Block.ok 16 data26_19 :=
  Block.pass (b := (Block.add (Block.part data27_11 3855 163) (Block.part data27_12 0 3103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 3855 163 (by decide +kernel)) (Block.ok.part holds27_12 0 3103 (by decide +kernel)))

theorem holds26_18 : Block.ok 16 data26_18 :=
  Block.pass (b := (Block.part data27_11 695 3160)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_11 695 3160 (by decide +kernel))

theorem holds26_17 : Block.ok 16 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_10 1763 2255) (Block.part data27_11 0 695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 1763 2255 (by decide +kernel)) (Block.ok.part holds27_11 0 695 (by decide +kernel)))

theorem holds26_16 : Block.ok 16 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_9 3022 996) (Block.part data27_10 0 1763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 3022 996 (by decide +kernel)) (Block.ok.part holds27_10 0 1763 (by decide +kernel)))

theorem holds26_15 : Block.ok 16 data26_15 :=
  Block.pass (b := (Block.part data27_9 213 2809)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_9 213 2809 (by decide +kernel))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_8 1303 2715) (Block.part data27_9 0 213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 1303 2715 (by decide +kernel)) (Block.ok.part holds27_9 0 213 (by decide +kernel)))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_7 2366 1652) (Block.part data27_8 0 1303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 2366 1652 (by decide +kernel)) (Block.ok.part holds27_8 0 1303 (by decide +kernel)))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_6 3566 452) (Block.part data27_7 0 2366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 3566 452 (by decide +kernel)) (Block.ok.part holds27_7 0 2366 (by decide +kernel)))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.part data27_6 846 2720)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_6 846 2720 (by decide +kernel))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_5 2012 2006) (Block.part data27_6 0 846))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 2012 2006 (by decide +kernel)) (Block.ok.part holds27_6 0 846 (by decide +kernel)))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_4 3025 993) (Block.part data27_5 0 2012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 3025 993 (by decide +kernel)) (Block.ok.part holds27_5 0 2012 (by decide +kernel)))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.part data27_4 288 2737)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_4 288 2737 (by decide +kernel))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_3 1834 2184) (Block.part data27_4 0 288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 1834 2184 (by decide +kernel)) (Block.ok.part holds27_4 0 288 (by decide +kernel)))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_2 3414 604) (Block.part data27_3 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 3414 604 (by decide +kernel)) (Block.ok.part holds27_3 0 1834 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.part data27_2 1266 2148)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_2 1266 2148 (by decide +kernel))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_1 2790 1228) (Block.part data27_2 0 1266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 2790 1228 (by decide +kernel)) (Block.ok.part holds27_2 0 1266 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.part data27_1 451 2339)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 451 2339 (by decide +kernel))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_0 2762 1256) (Block.part data27_1 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 2762 1256 (by decide +kernel)) (Block.ok.part holds27_1 0 451 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part data27_0 1470 1292)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 1470 1292 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1470)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1470 (by decide +kernel))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part data26_23 3839 137) data26_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_23 3839 137 (by decide +kernel)) holds26_24)

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part data26_22 3618 358) (Block.part data26_23 0 3839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_22 3618 358 (by decide +kernel)) (Block.ok.part holds26_23 0 3839 (by decide +kernel)))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part data26_21 3592 384) (Block.part data26_22 0 3618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_21 3592 384 (by decide +kernel)) (Block.ok.part holds26_22 0 3618 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.part data26_21 83 3509)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_21 83 3509 (by decide +kernel))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part data26_20 683 3292) (Block.part data26_21 0 83))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 683 3292 (by decide +kernel)) (Block.ok.part holds26_21 0 83 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part data26_19 1016 2960) (Block.part data26_20 0 683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 1016 2960 (by decide +kernel)) (Block.ok.part holds26_20 0 683 (by decide +kernel)))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part data26_18 1264 2712) (Block.part data26_19 0 1016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 1264 2712 (by decide +kernel)) (Block.ok.part holds26_19 0 1016 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_17 1637 2339) (Block.part data26_18 0 1264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 1637 2339 (by decide +kernel)) (Block.ok.part holds26_18 0 1264 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_16 2123 1853) (Block.part data26_17 0 1637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 2123 1853 (by decide +kernel)) (Block.ok.part holds26_17 0 1637 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_15 2390 1585) (Block.part data26_16 0 2123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 2390 1585 (by decide +kernel)) (Block.ok.part holds26_16 0 2123 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_14 2786 1190) (Block.part data26_15 0 2390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 2786 1190 (by decide +kernel)) (Block.ok.part holds26_15 0 2390 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_13 3248 728) (Block.part data26_14 0 2786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 3248 728 (by decide +kernel)) (Block.ok.part holds26_14 0 2786 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_12 3791 185) (Block.part data26_13 0 3248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 3791 185 (by decide +kernel)) (Block.ok.part holds26_13 0 3248 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.part data26_12 257 3534)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_12 257 3534 (by decide +kernel))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_11 797 3179) (Block.part data26_12 0 257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 797 3179 (by decide +kernel)) (Block.ok.part holds26_12 0 257 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_10 1499 2476) (Block.part data26_11 0 797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 1499 2476 (by decide +kernel)) (Block.ok.part holds26_11 0 797 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_9 2288 1688) (Block.part data26_10 0 1499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 2288 1688 (by decide +kernel)) (Block.ok.part holds26_10 0 1499 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_8 3033 943) (Block.part data26_9 0 2288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 3033 943 (by decide +kernel)) (Block.ok.part holds26_9 0 2288 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_7 3706 270) (Block.part data26_8 0 3033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 3706 270 (by decide +kernel)) (Block.ok.part holds26_8 0 3033 (by decide +kernel)))
