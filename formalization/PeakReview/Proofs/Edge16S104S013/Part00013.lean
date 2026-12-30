module

public import PeakReview.Proofs.Edge16S104S013.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,764 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.add (Block.part data9_19 2317 1526) (Block.part data9_20 0 1088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 2317 1526 (by decide +kernel)) (Block.ok.part holds9_20 0 1088 (by decide +kernel)))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.add (Block.part data9_18 3620 223) (Block.part data9_19 0 2317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 3620 223 (by decide +kernel)) (Block.ok.part holds9_19 0 2317 (by decide +kernel)))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.part data9_18 858 2762)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_18 858 2762 (by decide +kernel))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.add (Block.part data9_17 1926 1917) (Block.part data9_18 0 858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 1926 1917 (by decide +kernel)) (Block.ok.part holds9_18 0 858 (by decide +kernel)))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_16 2913 930) (Block.part data9_17 0 1926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 2913 930 (by decide +kernel)) (Block.ok.part holds9_17 0 1926 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.part data9_16 163 2750)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_16 163 2750 (by decide +kernel))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_15 1241 2601) (Block.part data9_16 0 163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 1241 2601 (by decide +kernel)) (Block.ok.part holds9_16 0 163 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_14 2292 1551) (Block.part data9_15 0 1241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2292 1551 (by decide +kernel)) (Block.ok.part holds9_15 0 1241 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_13 3286 557) (Block.part data9_14 0 2292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 3286 557 (by decide +kernel)) (Block.ok.part holds9_14 0 2292 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.part data9_13 397 2889)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_13 397 2889 (by decide +kernel))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_12 1413 2430) (Block.part data9_13 0 397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 1413 2430 (by decide +kernel)) (Block.ok.part holds9_13 0 397 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_11 2338 1505) (Block.part data9_12 0 1413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2338 1505 (by decide +kernel)) (Block.ok.part holds9_12 0 1413 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_10 3340 502) (Block.part data9_11 0 2338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3340 502 (by decide +kernel)) (Block.ok.part holds9_11 0 2338 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.part data9_10 528 2812)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 528 2812 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_9 1790 2053) (Block.part data9_10 0 528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 1790 2053 (by decide +kernel)) (Block.ok.part holds9_10 0 528 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_8 3174 669) (Block.part data9_9 0 1790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3174 669 (by decide +kernel)) (Block.ok.part holds9_9 0 1790 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_8 474 2700)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 474 2700 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_7 1616 2227) (Block.part data9_8 0 474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1616 2227 (by decide +kernel)) (Block.ok.part holds9_8 0 474 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_6 2736 1107) (Block.part data9_7 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2736 1107 (by decide +kernel)) (Block.ok.part holds9_7 0 1616 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_6 11 2725)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 11 2725 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 1096 2746) (Block.part data9_6 0 11))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1096 2746 (by decide +kernel)) (Block.ok.part holds9_6 0 11 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 2393 1450) (Block.part data9_5 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2393 1450 (by decide +kernel)) (Block.ok.part holds9_5 0 1096 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_3 3655 188) (Block.part data9_4 0 2393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3655 188 (by decide +kernel)) (Block.ok.part holds9_4 0 2393 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_3 1108 2547)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 1108 2547 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_2 2299 1544) (Block.part data9_3 0 1108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2299 1544 (by decide +kernel)) (Block.ok.part holds9_3 0 1108 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 3588 255) (Block.part data9_2 0 2299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 3588 255 (by decide +kernel)) (Block.ok.part holds9_2 0 2299 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 1216 2372)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1216 2372 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2576 1266) (Block.part data9_1 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2576 1266 (by decide +kernel)) (Block.ok.part holds9_1 0 1216 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2576)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2576 (by decide +kernel))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.part data8_29 250 3701)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_29 250 3701 (by decide +kernel))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.add (Block.part data8_28 496 3454) (Block.part data8_29 0 250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 496 3454 (by decide +kernel)) (Block.ok.part holds8_29 0 250 (by decide +kernel)))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_27 757 3194) (Block.part data8_28 0 496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 757 3194 (by decide +kernel)) (Block.ok.part holds8_28 0 496 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_26 976 2974) (Block.part data8_27 0 757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 976 2974 (by decide +kernel)) (Block.ok.part holds8_27 0 757 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_25 1162 2788) (Block.part data8_26 0 976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 1162 2788 (by decide +kernel)) (Block.ok.part holds8_26 0 976 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_24 1359 2592) (Block.part data8_25 0 1162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 1359 2592 (by decide +kernel)) (Block.ok.part holds8_25 0 1162 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_23 1454 2496) (Block.part data8_24 0 1359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 1454 2496 (by decide +kernel)) (Block.ok.part holds8_24 0 1359 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_22 1703 2247) (Block.part data8_23 0 1454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 1703 2247 (by decide +kernel)) (Block.ok.part holds8_23 0 1454 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_21 1868 2083) (Block.part data8_22 0 1703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 1868 2083 (by decide +kernel)) (Block.ok.part holds8_22 0 1703 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_20 2042 1908) (Block.part data8_21 0 1868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 2042 1908 (by decide +kernel)) (Block.ok.part holds8_21 0 1868 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_19 2319 1632) (Block.part data8_20 0 2042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 2319 1632 (by decide +kernel)) (Block.ok.part holds8_20 0 2042 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_18 2472 1478) (Block.part data8_19 0 2319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 2472 1478 (by decide +kernel)) (Block.ok.part holds8_19 0 2319 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_17 2584 1366) (Block.part data8_18 0 2472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2584 1366 (by decide +kernel)) (Block.ok.part holds8_18 0 2472 (by decide +kernel)))
