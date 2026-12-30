module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S072S006.Data

/-! Terminal root 16. The kernel checks every transition on 161,153 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1155 1247)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1155 1247 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1155)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1155 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1643 1763)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1643 1763 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3323 82) (Block.part data10_1 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3323 82 (by decide +kernel)) (Block.ok.part holds10_1 0 1643 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1685 1638)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1685 1638 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1685)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1685 (by decide +kernel))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_3 2057 1725)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 2057 1725 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.part data9_3 419 1638)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 419 1638 (by decide +kernel))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_2 2424 1357) (Block.part data9_3 0 419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2424 1357 (by decide +kernel)) (Block.ok.part holds9_3 0 419 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_2 664 1760)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 664 1760 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_1 2846 936) (Block.part data9_2 0 664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2846 936 (by decide +kernel)) (Block.ok.part holds9_2 0 664 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.part data9_1 1241 1605)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1241 1605 (by decide +kernel))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_0 3166 615) (Block.part data9_1 0 1241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3166 615 (by decide +kernel)) (Block.ok.part holds9_1 0 1241 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 1529 1637)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1529 1637 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1529)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1529 (by decide +kernel))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.part data8_8 2140 1571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 2140 1571 (by decide +kernel))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_8 352 1788)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 352 1788 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_7 2216 1494) (Block.part data8_8 0 352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2216 1494 (by decide +kernel)) (Block.ok.part holds8_8 0 352 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.part data8_7 403 1813)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_7 403 1813 (by decide +kernel))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_6 2287 1423) (Block.part data8_7 0 403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2287 1423 (by decide +kernel)) (Block.ok.part holds8_7 0 403 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.part data8_6 450 1837)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 450 1837 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_5 2220 1490) (Block.part data8_6 0 450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2220 1490 (by decide +kernel)) (Block.ok.part holds8_6 0 450 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.part data8_5 79 2141)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 79 2141 (by decide +kernel))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_4 1690 2020) (Block.part data8_5 0 79))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1690 2020 (by decide +kernel)) (Block.ok.part holds8_5 0 79 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_3 3330 380) (Block.part data8_4 0 1690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3330 380 (by decide +kernel)) (Block.ok.part holds8_4 0 1690 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_3 1419 1911)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 1419 1911 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_2 3290 420) (Block.part data8_3 0 1419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 3290 420 (by decide +kernel)) (Block.ok.part holds8_3 0 1419 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_2 1386 1904)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 1386 1904 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_1 3085 625) (Block.part data8_2 0 1386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3085 625 (by decide +kernel)) (Block.ok.part holds8_2 0 1386 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_1 1305 1780)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1305 1780 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_0 3248 462) (Block.part data8_1 0 1305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3248 462 (by decide +kernel)) (Block.ok.part holds8_1 0 1305 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1586 1662)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1586 1662 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1586)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1586 (by decide +kernel))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.part data7_17 855 3123)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_17 855 3123 (by decide +kernel))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_16 1800 2177) (Block.part data7_17 0 855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1800 2177 (by decide +kernel)) (Block.ok.part holds7_17 0 855 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_15 2798 1179) (Block.part data7_16 0 1800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2798 1179 (by decide +kernel)) (Block.ok.part holds7_16 0 1800 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_14 3877 101) (Block.part data7_15 0 2798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 3877 101 (by decide +kernel)) (Block.ok.part holds7_15 0 2798 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.part data7_14 1073 2804)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_14 1073 2804 (by decide +kernel))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_13 2285 1692) (Block.part data7_14 0 1073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2285 1692 (by decide +kernel)) (Block.ok.part holds7_14 0 1073 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_12 3611 366) (Block.part data7_13 0 2285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 3611 366 (by decide +kernel)) (Block.ok.part holds7_13 0 2285 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.part data7_12 1003 2608)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_12 1003 2608 (by decide +kernel))
