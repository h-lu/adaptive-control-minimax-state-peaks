module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S086S002.Data

/-! Terminal root 16. The kernel checks every transition on 158,087 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 296 165)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 296 165 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 296)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 296 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_1 1260 1085)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1260 1085 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_0 2191 153) (Block.part data7_1 0 1260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2191 153 (by decide +kernel)) (Block.ok.part holds7_1 0 1260 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_0 1207 984)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1207 984 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 720 487)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 720 487 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 720)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 720 (by decide +kernel))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.part data6_4 1821 2152)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 1821 2152 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_3 3638 334) (Block.part data6_4 0 1821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3638 334 (by decide +kernel)) (Block.ok.part holds6_4 0 1821 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_3 1707 1931)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 1707 1931 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_2 3521 451) (Block.part data6_3 0 1707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 3521 451 (by decide +kernel)) (Block.ok.part holds6_3 0 1707 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_2 1688 1833)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 1688 1833 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_2 22 1666)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 22 1666 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 2323 1649) (Block.part data6_2 0 22))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2323 1649 (by decide +kernel)) (Block.ok.part holds6_2 0 22 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 399 1924)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 399 1924 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2140 1832) (Block.part data6_1 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2140 1832 (by decide +kernel)) (Block.ok.part holds6_1 0 399 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2140)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2140 (by decide +kernel))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.part data5_9 774 3106)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_9 774 3106 (by decide +kernel))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_8 1441 2438) (Block.part data5_9 0 774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1441 2438 (by decide +kernel)) (Block.ok.part holds5_9 0 774 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_7 2254 1625) (Block.part data5_8 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2254 1625 (by decide +kernel)) (Block.ok.part holds5_8 0 1441 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_6 2850 1030) (Block.part data5_7 0 2254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2850 1030 (by decide +kernel)) (Block.ok.part holds5_7 0 2254 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_5 3367 512) (Block.part data5_6 0 2850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3367 512 (by decide +kernel)) (Block.ok.part holds5_6 0 2850 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_5 389 2978)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 389 2978 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 1515 2364) (Block.part data5_5 0 389))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1515 2364 (by decide +kernel)) (Block.ok.part holds5_5 0 389 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 2680 1200) (Block.part data5_4 0 1515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2680 1200 (by decide +kernel)) (Block.ok.part holds5_4 0 1515 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 3768 111) (Block.part data5_3 0 2680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3768 111 (by decide +kernel)) (Block.ok.part holds5_3 0 2680 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_2 951 2817)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 951 2817 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1898 1981) (Block.part data5_2 0 951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1898 1981 (by decide +kernel)) (Block.ok.part holds5_2 0 951 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2872 1007) (Block.part data5_1 0 1898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2872 1007 (by decide +kernel)) (Block.ok.part holds5_1 0 1898 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2872)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2872 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_12 83 3690)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_12 83 3690 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_11 75 3697) (Block.part data4_12 0 83))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 75 3697 (by decide +kernel)) (Block.ok.part holds4_12 0 83 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_10 118 3655) (Block.part data4_11 0 75))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 118 3655 (by decide +kernel)) (Block.ok.part holds4_11 0 75 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 3747 26) (Block.add data4_9 (Block.part data4_10 0 118)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3747 26 (by decide +kernel)) (Block.ok.add holds4_9 (Block.ok.part holds4_10 0 118 (by decide +kernel))))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 3687 85) (Block.part data4_8 0 3747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3687 85 (by decide +kernel)) (Block.ok.part holds4_8 0 3747 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_7 215 3472)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 215 3472 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 728 3045) (Block.part data4_7 0 215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 728 3045 (by decide +kernel)) (Block.ok.part holds4_7 0 215 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 1172 2600) (Block.part data4_6 0 728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1172 2600 (by decide +kernel)) (Block.ok.part holds4_6 0 728 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 1758 2015) (Block.part data4_5 0 1172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1758 2015 (by decide +kernel)) (Block.ok.part holds4_5 0 1172 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 2145 1627) (Block.part data4_4 0 1758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2145 1627 (by decide +kernel)) (Block.ok.part holds4_4 0 1758 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 2483 1290) (Block.part data4_3 0 2145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2483 1290 (by decide +kernel)) (Block.ok.part holds4_3 0 2145 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2918 854) (Block.part data4_2 0 2483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2918 854 (by decide +kernel)) (Block.ok.part holds4_2 0 2483 (by decide +kernel)))
