module

public import PeakReview.Proofs.Edge16S101S011.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,956 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_4 2233 1708) (Block.part data10_5 0 637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2233 1708 (by decide +kernel)) (Block.ok.part holds10_5 0 637 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_3 3740 200) (Block.part data10_4 0 2233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3740 200 (by decide +kernel)) (Block.ok.part holds10_4 0 2233 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_3 1309 2431)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 1309 2431 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_2 2741 1200) (Block.part data10_3 0 1309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2741 1200 (by decide +kernel)) (Block.ok.part holds10_3 0 1309 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_2 154 2587)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 154 2587 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 1392 2548) (Block.part data10_2 0 154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1392 2548 (by decide +kernel)) (Block.ok.part holds10_2 0 154 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2747 1193) (Block.part data10_1 0 1392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2747 1193 (by decide +kernel)) (Block.ok.part holds10_1 0 1392 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2747)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2747 (by decide +kernel))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.part data9_19 890 3121)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_19 890 3121 (by decide +kernel))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_18 1918 2092) (Block.part data9_19 0 890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 1918 2092 (by decide +kernel)) (Block.ok.part holds9_19 0 890 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_17 3100 910) (Block.part data9_18 0 1918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 3100 910 (by decide +kernel)) (Block.ok.part holds9_18 0 1918 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.part data9_17 444 2656)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_17 444 2656 (by decide +kernel))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_16 1731 2280) (Block.part data9_17 0 444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 1731 2280 (by decide +kernel)) (Block.ok.part holds9_17 0 444 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_15 2936 1074) (Block.part data9_16 0 1731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2936 1074 (by decide +kernel)) (Block.ok.part holds9_16 0 1731 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.part data9_15 51 2885)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_15 51 2885 (by decide +kernel))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_14 1205 2805) (Block.part data9_15 0 51))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 1205 2805 (by decide +kernel)) (Block.ok.part holds9_15 0 51 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_13 2443 1568) (Block.part data9_14 0 1205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 2443 1568 (by decide +kernel)) (Block.ok.part holds9_14 0 1205 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_12 3771 239) (Block.part data9_13 0 2443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 3771 239 (by decide +kernel)) (Block.ok.part holds9_13 0 2443 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.part data9_12 1062 2709)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_12 1062 2709 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_11 2216 1794) (Block.part data9_12 0 1062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2216 1794 (by decide +kernel)) (Block.ok.part holds9_12 0 1062 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_10 3479 531) (Block.part data9_11 0 2216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3479 531 (by decide +kernel)) (Block.ok.part holds9_11 0 2216 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_10 665 2814)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 665 2814 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_9 1346 2665) (Block.part data9_10 0 665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 1346 2665 (by decide +kernel)) (Block.ok.part holds9_10 0 665 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_8 1816 2194) (Block.part data9_9 0 1346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1816 2194 (by decide +kernel)) (Block.ok.part holds9_9 0 1346 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_7 2303 1707) (Block.part data9_8 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2303 1707 (by decide +kernel)) (Block.ok.part holds9_8 0 1816 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_6 2757 1254) (Block.part data9_7 0 2303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2757 1254 (by decide +kernel)) (Block.ok.part holds9_7 0 2303 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_5 3298 712) (Block.part data9_6 0 2757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3298 712 (by decide +kernel)) (Block.ok.part holds9_6 0 2757 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 3904 106) (Block.part data9_5 0 3298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3904 106 (by decide +kernel)) (Block.ok.part holds9_5 0 3298 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_4 421 3483)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 421 3483 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_3 1049 2962) (Block.part data9_4 0 421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1049 2962 (by decide +kernel)) (Block.ok.part holds9_4 0 421 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 1609 2401) (Block.part data9_3 0 1049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1609 2401 (by decide +kernel)) (Block.ok.part holds9_3 0 1049 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 2330 1680) (Block.part data9_2 0 1609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2330 1680 (by decide +kernel)) (Block.ok.part holds9_2 0 1609 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 3031 979) (Block.part data9_1 0 2330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3031 979 (by decide +kernel)) (Block.ok.part holds9_1 0 2330 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 3031)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 3031 (by decide +kernel))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.part data8_25 491 3473)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_25 491 3473 (by decide +kernel))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_24 992 2971) (Block.part data8_25 0 491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 992 2971 (by decide +kernel)) (Block.ok.part holds8_25 0 491 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_23 1614 2349) (Block.part data8_24 0 992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 1614 2349 (by decide +kernel)) (Block.ok.part holds8_24 0 992 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_22 2074 1889) (Block.part data8_23 0 1614))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 2074 1889 (by decide +kernel)) (Block.ok.part holds8_23 0 1614 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_21 2546 1417) (Block.part data8_22 0 2074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 2546 1417 (by decide +kernel)) (Block.ok.part holds8_22 0 2074 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_20 2982 981) (Block.part data8_21 0 2546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 2982 981 (by decide +kernel)) (Block.ok.part holds8_21 0 2546 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_19 3298 665) (Block.part data8_20 0 2982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 3298 665 (by decide +kernel)) (Block.ok.part holds8_20 0 2982 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_18 3477 486) (Block.part data8_19 0 3298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 3477 486 (by decide +kernel)) (Block.ok.part holds8_19 0 3298 (by decide +kernel)))
