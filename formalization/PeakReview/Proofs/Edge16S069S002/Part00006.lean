module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S069S002.Data

/-! Terminal root 16. The kernel checks every transition on 165,322 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 969 990)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 969 990 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 969)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 969 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 859 2070)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 859 2070 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 1650 1279) (Block.part data8_1 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 1650 1279 (by decide +kernel)) (Block.ok.part holds8_1 0 859 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1650)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1650 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_2 1710 1999)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1710 1999 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 3003 706) (Block.part data7_2 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3003 706 (by decide +kernel)) (Block.ok.part holds7_2 0 1710 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 408 2595)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 408 2595 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 1756 1952) (Block.part data7_1 0 408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 1756 1952 (by decide +kernel)) (Block.ok.part holds7_1 0 408 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1756)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1756 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_4 1494 2266)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 1494 2266 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_3 3038 722) (Block.part data6_4 0 1494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3038 722 (by decide +kernel)) (Block.ok.part holds6_4 0 1494 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_3 591 2447)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 591 2447 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 1931 1829) (Block.part data6_3 0 591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1931 1829 (by decide +kernel)) (Block.ok.part holds6_3 0 591 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 3124 636) (Block.part data6_2 0 1931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3124 636 (by decide +kernel)) (Block.ok.part holds6_2 0 1931 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 627 2497)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 627 2497 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1948 1812) (Block.part data6_1 0 627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1948 1812 (by decide +kernel)) (Block.ok.part holds6_1 0 627 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1948)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1948 (by decide +kernel))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.part data5_7 1573 2248)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_7 1573 2248 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_6 3092 728) (Block.part data5_7 0 1573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3092 728 (by decide +kernel)) (Block.ok.part holds5_7 0 1573 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.part data5_6 885 2207)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_6 885 2207 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_5 2204 1616) (Block.part data5_6 0 885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2204 1616 (by decide +kernel)) (Block.ok.part holds5_6 0 885 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_4 3138 682) (Block.part data5_5 0 2204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3138 682 (by decide +kernel)) (Block.ok.part holds5_5 0 2204 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_4 186 2952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 186 2952 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 1102 2719) (Block.part data5_4 0 186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1102 2719 (by decide +kernel)) (Block.ok.part holds5_4 0 186 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 2155 1665) (Block.part data5_3 0 1102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2155 1665 (by decide +kernel)) (Block.ok.part holds5_3 0 1102 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 3385 435) (Block.part data5_2 0 2155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3385 435 (by decide +kernel)) (Block.ok.part holds5_2 0 2155 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 841 2544)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 841 2544 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2132 1688) (Block.part data5_1 0 841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2132 1688 (by decide +kernel)) (Block.ok.part holds5_1 0 841 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2132)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2132 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_11 631 3322)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_11 631 3322 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_10 1161 2791) (Block.part data4_11 0 631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 1161 2791 (by decide +kernel)) (Block.ok.part holds4_11 0 631 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_9 1632 2320) (Block.part data4_10 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 1632 2320 (by decide +kernel)) (Block.ok.part holds4_10 0 1161 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 2193 1760) (Block.part data4_9 0 1632))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2193 1760 (by decide +kernel)) (Block.ok.part holds4_9 0 1632 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 2721 1231) (Block.part data4_8 0 2193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2721 1231 (by decide +kernel)) (Block.ok.part holds4_8 0 2193 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 3188 764) (Block.part data4_7 0 2721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3188 764 (by decide +kernel)) (Block.ok.part holds4_7 0 2721 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 3529 424) (Block.part data4_6 0 3188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3529 424 (by decide +kernel)) (Block.ok.part holds4_6 0 3188 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 3786 166) (Block.part data4_5 0 3529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3786 166 (by decide +kernel)) (Block.ok.part holds4_5 0 3529 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_4 204 3582)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 204 3582 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 738 3214) (Block.part data4_4 0 204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 738 3214 (by decide +kernel)) (Block.ok.part holds4_4 0 204 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1413 2540) (Block.part data4_3 0 738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1413 2540 (by decide +kernel)) (Block.ok.part holds4_3 0 738 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2276 1676) (Block.part data4_2 0 1413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2276 1676 (by decide +kernel)) (Block.ok.part holds4_2 0 1413 (by decide +kernel)))
