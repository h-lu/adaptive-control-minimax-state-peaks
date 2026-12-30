module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S084S007.Data

/-! Terminal root 16. The kernel checks every transition on 163,288 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S007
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

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_0 1548 499)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1548 499 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 822 726)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 822 726 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 822 (by decide +kernel))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.part data8_2 2652 1018)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 2652 1018 (by decide +kernel))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_2 1639 1013)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 1639 1013 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_2 875 764)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 875 764 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_2 156 719)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_2 156 719 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_1 2922 748) (Block.part data8_2 0 156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2922 748 (by decide +kernel)) (Block.ok.part holds8_2 0 156 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_1 1698 1224)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1698 1224 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_1 424 1274)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 424 1274 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_0 2774 896) (Block.part data8_1 0 424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2774 896 (by decide +kernel)) (Block.ok.part holds8_1 0 424 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 1351 1423)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1351 1423 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1351)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1351 (by decide +kernel))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.part data7_9 1967 1799)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_9 1967 1799 (by decide +kernel))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.part data7_9 215 1752)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_9 215 1752 (by decide +kernel))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_8 2114 1651) (Block.part data7_9 0 215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2114 1651 (by decide +kernel)) (Block.ok.part holds7_9 0 215 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.part data7_8 126 1988)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_8 126 1988 (by decide +kernel))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_7 2054 1711) (Block.part data7_8 0 126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2054 1711 (by decide +kernel)) (Block.ok.part holds7_8 0 126 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.part data7_7 135 1919)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_7 135 1919 (by decide +kernel))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_6 2118 1648) (Block.part data7_7 0 135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2118 1648 (by decide +kernel)) (Block.ok.part holds7_7 0 135 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_6 461 1657)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 461 1657 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_5 2657 1108) (Block.part data7_6 0 461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2657 1108 (by decide +kernel)) (Block.ok.part holds7_6 0 461 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.part data7_5 1102 1555)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 1102 1555 (by decide +kernel))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_4 3209 556) (Block.part data7_5 0 1102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3209 556 (by decide +kernel)) (Block.ok.part holds7_5 0 1102 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_4 1364 1845)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 1364 1845 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_3 3059 707) (Block.part data7_4 0 1364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 3059 707 (by decide +kernel)) (Block.ok.part holds7_4 0 1364 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_3 744 2315)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 744 2315 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_2 2015 1750) (Block.part data7_3 0 744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2015 1750 (by decide +kernel)) (Block.ok.part holds7_3 0 744 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 3314 451) (Block.part data7_2 0 2015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3314 451 (by decide +kernel)) (Block.ok.part holds7_2 0 2015 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 886 2428)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 886 2428 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2341 1424) (Block.part data7_1 0 886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2341 1424 (by decide +kernel)) (Block.ok.part holds7_1 0 886 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2341)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2341 (by decide +kernel))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.part data6_18 947 3073)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_18 947 3073 (by decide +kernel))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_17 1977 2042) (Block.part data6_18 0 947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1977 2042 (by decide +kernel)) (Block.ok.part holds6_18 0 947 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_16 2970 1049) (Block.part data6_17 0 1977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 2970 1049 (by decide +kernel)) (Block.ok.part holds6_17 0 1977 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_15 3908 112) (Block.part data6_16 0 2970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 3908 112 (by decide +kernel)) (Block.ok.part holds6_16 0 2970 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.part data6_15 804 3104)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_15 804 3104 (by decide +kernel))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_14 1658 2361) (Block.part data6_15 0 804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 1658 2361 (by decide +kernel)) (Block.ok.part holds6_15 0 804 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_13 2697 1322) (Block.part data6_14 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 2697 1322 (by decide +kernel)) (Block.ok.part holds6_14 0 1658 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_12 3789 230) (Block.part data6_13 0 2697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 3789 230 (by decide +kernel)) (Block.ok.part holds6_13 0 2697 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.part data6_12 916 2873)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_12 916 2873 (by decide +kernel))
