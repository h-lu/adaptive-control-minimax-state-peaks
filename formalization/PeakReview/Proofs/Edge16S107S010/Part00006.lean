module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107S010.Data

/-! Terminal root 16. The kernel checks every transition on 163,209 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1545 2146)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1545 2146 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1545)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1545 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_1 1745 1456)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1745 1456 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 323 1422)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 323 1422 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 1638 1562) (Block.part data11_1 0 323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 1638 1562 (by decide +kernel)) (Block.ok.part holds11_1 0 323 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1638)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1638 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 940 2336)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 940 2336 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 2647 628) (Block.part data10_3 0 940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2647 628 (by decide +kernel)) (Block.ok.part holds10_3 0 940 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_2 1106 1541)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1106 1541 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 2230 1046) (Block.part data10_2 0 1106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2230 1046 (by decide +kernel)) (Block.ok.part holds10_2 0 1106 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 165 2065)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 165 2065 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 1503 1772) (Block.part data10_1 0 165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 1503 1772 (by decide +kernel)) (Block.ok.part holds10_1 0 165 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1503)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1503 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_6 1246 2213)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 1246 2213 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_5 2668 790) (Block.part data9_6 0 1246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2668 790 (by decide +kernel)) (Block.ok.part holds9_6 0 1246 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_5 1162 1506)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 1162 1506 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_4 3218 241) (Block.part data9_5 0 1162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3218 241 (by decide +kernel)) (Block.ok.part holds9_5 0 1162 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_4 1712 1506)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 1712 1506 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_4 133 1579)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 133 1579 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_3 1529 1929) (Block.part data9_4 0 133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1529 1929 (by decide +kernel)) (Block.ok.part holds9_4 0 133 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_2 2664 795) (Block.part data9_3 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2664 795 (by decide +kernel)) (Block.ok.part holds9_3 0 1529 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_2 556 2108)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 556 2108 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 2093 1365) (Block.part data9_2 0 556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2093 1365 (by decide +kernel)) (Block.ok.part holds9_2 0 556 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 219 1874)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 219 1874 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 1813 1645) (Block.part data9_1 0 219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 1813 1645 (by decide +kernel)) (Block.ok.part holds9_1 0 219 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1813)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1813 (by decide +kernel))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.part data8_12 1121 2711)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_12 1121 2711 (by decide +kernel))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_11 2252 1580) (Block.part data8_12 0 1121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2252 1580 (by decide +kernel)) (Block.ok.part holds8_12 0 1121 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_10 3586 245) (Block.part data8_11 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 3586 245 (by decide +kernel)) (Block.ok.part holds8_11 0 2252 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_10 1224 2362)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_10 1224 2362 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_9 2663 1169) (Block.part data8_10 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2663 1169 (by decide +kernel)) (Block.ok.part holds8_10 0 1224 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.part data8_9 245 2418)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_9 245 2418 (by decide +kernel))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_8 1730 2101) (Block.part data8_9 0 245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1730 2101 (by decide +kernel)) (Block.ok.part holds8_9 0 245 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_7 3279 553) (Block.part data8_8 0 1730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3279 553 (by decide +kernel)) (Block.ok.part holds8_8 0 1730 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.part data8_7 929 2350)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_7 929 2350 (by decide +kernel))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_6 2277 1554) (Block.part data8_7 0 929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2277 1554 (by decide +kernel)) (Block.ok.part holds8_7 0 929 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_5 3483 349) (Block.part data8_6 0 2277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 3483 349 (by decide +kernel)) (Block.ok.part holds8_6 0 2277 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_5 821 2662)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 821 2662 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_4 2193 1638) (Block.part data8_5 0 821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2193 1638 (by decide +kernel)) (Block.ok.part holds8_5 0 821 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_3 3618 214) (Block.part data8_4 0 2193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3618 214 (by decide +kernel)) (Block.ok.part holds8_4 0 2193 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_3 1190 2428)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 1190 2428 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 2652 1179) (Block.part data8_3 0 1190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2652 1179 (by decide +kernel)) (Block.ok.part holds8_3 0 1190 (by decide +kernel)))
