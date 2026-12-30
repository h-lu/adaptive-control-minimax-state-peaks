module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S096S002.Data

/-! Terminal root 16. The kernel checks every transition on 159,825 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 561 655)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 561 655 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 561)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 561 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 708 1743)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 708 1743 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 1334 1117) (Block.part data8_1 0 708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 1334 1117 (by decide +kernel)) (Block.ok.part holds8_1 0 708 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1334)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1334 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_2 2749 1275)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 2749 1275 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_2 1237 1512)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1237 1512 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_1 3575 449) (Block.part data7_2 0 1237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3575 449 (by decide +kernel)) (Block.ok.part holds7_2 0 1237 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_1 1878 1697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1878 1697 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 390 1488)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 390 1488 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 3070 953) (Block.part data7_1 0 390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3070 953 (by decide +kernel)) (Block.ok.part holds7_1 0 390 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1547 1523)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1547 1523 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1547)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1547 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.part data6_7 1388 2236)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_7 1388 2236 (by decide +kernel))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_6 2645 978) (Block.part data6_7 0 1388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2645 978 (by decide +kernel)) (Block.ok.part holds6_7 0 1388 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.part data6_6 185 2460)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_6 185 2460 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_5 1196 2427) (Block.part data6_6 0 185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1196 2427 (by decide +kernel)) (Block.ok.part holds6_6 0 185 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_4 2172 1451) (Block.part data6_5 0 1196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2172 1451 (by decide +kernel)) (Block.ok.part holds6_5 0 1196 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_3 3199 425) (Block.part data6_4 0 2172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3199 425 (by decide +kernel)) (Block.ok.part holds6_4 0 2172 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_3 781 2418)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 781 2418 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 2093 1530) (Block.part data6_3 0 781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2093 1530 (by decide +kernel)) (Block.ok.part holds6_3 0 781 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 3300 323) (Block.part data6_2 0 2093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3300 323 (by decide +kernel)) (Block.ok.part holds6_2 0 2093 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 862 2438)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 862 2438 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2048 1575) (Block.part data6_1 0 862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2048 1575 (by decide +kernel)) (Block.ok.part holds6_1 0 862 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2048)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2048 (by decide +kernel))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.part data5_11 859 2951)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_11 859 2951 (by decide +kernel))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_10 1653 2157) (Block.part data5_11 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1653 2157 (by decide +kernel)) (Block.ok.part holds5_11 0 859 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_9 2310 1500) (Block.part data5_10 0 1653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 2310 1500 (by decide +kernel)) (Block.ok.part holds5_10 0 1653 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_8 2752 1058) (Block.part data5_9 0 2310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2752 1058 (by decide +kernel)) (Block.ok.part holds5_9 0 2310 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_7 3185 625) (Block.part data5_8 0 2752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3185 625 (by decide +kernel)) (Block.ok.part holds5_8 0 2752 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_6 3468 342) (Block.part data5_7 0 3185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3468 342 (by decide +kernel)) (Block.ok.part holds5_7 0 3185 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_5 3625 185) (Block.part data5_6 0 3468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3625 185 (by decide +kernel)) (Block.ok.part holds5_6 0 3468 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_5 127 3498)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 127 3498 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 426 3384) (Block.part data5_5 0 127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 426 3384 (by decide +kernel)) (Block.ok.part holds5_5 0 127 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 891 2919) (Block.part data5_4 0 426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 891 2919 (by decide +kernel)) (Block.ok.part holds5_4 0 426 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 1530 2280) (Block.part data5_3 0 891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1530 2280 (by decide +kernel)) (Block.ok.part holds5_3 0 891 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2304 1506) (Block.part data5_2 0 1530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2304 1506 (by decide +kernel)) (Block.ok.part holds5_2 0 1530 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3090 720) (Block.part data5_1 0 2304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3090 720 (by decide +kernel)) (Block.ok.part holds5_1 0 2304 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3090)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3090 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.part data4_13 533 3394)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_13 533 3394 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_12 1017 2909) (Block.part data4_13 0 533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 1017 2909 (by decide +kernel)) (Block.ok.part holds4_13 0 533 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_11 1587 2339) (Block.part data4_12 0 1017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 1587 2339 (by decide +kernel)) (Block.ok.part holds4_12 0 1017 (by decide +kernel)))
