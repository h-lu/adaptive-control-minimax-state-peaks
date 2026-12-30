module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S086S000.Data

/-! Terminal root 16. The kernel checks every transition on 160,356 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S000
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
  Block.pass (b := (Block.part data8_0 576 604)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 576 604 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 576)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 576 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_1 1231 1012)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1231 1012 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_1 284 947)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 284 947 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_0 1752 491) (Block.part data7_1 0 284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 1752 491 (by decide +kernel)) (Block.ok.part holds7_1 0 284 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_0 1153 599)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1153 599 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 495 658)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 495 658 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 495)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 495 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.part data6_5 815 2665)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 815 2665 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_4 1854 1625) (Block.part data6_5 0 815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1854 1625 (by decide +kernel)) (Block.ok.part holds6_5 0 815 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_3 2879 600) (Block.part data6_4 0 1854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2879 600 (by decide +kernel)) (Block.ok.part holds6_4 0 1854 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.part data6_3 335 2544)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 335 2544 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_2 1404 2075) (Block.part data6_3 0 335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1404 2075 (by decide +kernel)) (Block.ok.part holds6_3 0 335 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 2742 737) (Block.part data6_2 0 1404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2742 737 (by decide +kernel)) (Block.ok.part holds6_2 0 1404 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 599 2143)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 599 2143 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1743 1736) (Block.part data6_1 0 599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1743 1736 (by decide +kernel)) (Block.ok.part holds6_1 0 599 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1743)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1743 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.part data5_8 585 3356)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_8 585 3356 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_7 1223 2718) (Block.part data5_8 0 585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1223 2718 (by decide +kernel)) (Block.ok.part holds5_8 0 585 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_6 1790 2151) (Block.part data5_7 0 1223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1790 2151 (by decide +kernel)) (Block.ok.part holds5_7 0 1223 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_5 2312 1629) (Block.part data5_6 0 1790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2312 1629 (by decide +kernel)) (Block.ok.part holds5_6 0 1790 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 2685 1255) (Block.part data5_5 0 2312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2685 1255 (by decide +kernel)) (Block.ok.part holds5_5 0 2312 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 2966 975) (Block.part data5_4 0 2685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2966 975 (by decide +kernel)) (Block.ok.part holds5_4 0 2685 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 3549 392) (Block.part data5_3 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3549 392 (by decide +kernel)) (Block.ok.part holds5_3 0 2966 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_2 783 2766)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 783 2766 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1806 2135) (Block.part data5_2 0 783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1806 2135 (by decide +kernel)) (Block.ok.part holds5_2 0 783 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2677 1263) (Block.part data5_1 0 1806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2677 1263 (by decide +kernel)) (Block.ok.part holds5_1 0 1806 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2677)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2677 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.part data4_10 519 3252)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_10 519 3252 (by decide +kernel))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_9 871 2899) (Block.part data4_10 0 519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 871 2899 (by decide +kernel)) (Block.ok.part holds4_10 0 519 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 1305 2466) (Block.part data4_9 0 871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1305 2466 (by decide +kernel)) (Block.ok.part holds4_9 0 871 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 1719 2051) (Block.part data4_8 0 1305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1719 2051 (by decide +kernel)) (Block.ok.part holds4_8 0 1305 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 2052 1719) (Block.part data4_7 0 1719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2052 1719 (by decide +kernel)) (Block.ok.part holds4_7 0 1719 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 2405 1365) (Block.part data4_6 0 2052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2405 1365 (by decide +kernel)) (Block.ok.part holds4_6 0 2052 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 2776 995) (Block.part data4_5 0 2405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2776 995 (by decide +kernel)) (Block.ok.part holds4_5 0 2405 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 3301 469) (Block.part data4_4 0 2776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3301 469 (by decide +kernel)) (Block.ok.part holds4_4 0 2776 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_3 337 2964)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 337 2964 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1307 2464) (Block.part data4_3 0 337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1307 2464 (by decide +kernel)) (Block.ok.part holds4_3 0 337 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2085 1685) (Block.part data4_2 0 1307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2085 1685 (by decide +kernel)) (Block.ok.part holds4_2 0 1307 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2825 945) (Block.part data4_1 0 2085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2825 945 (by decide +kernel)) (Block.ok.part holds4_1 0 2085 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2825)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2825 (by decide +kernel))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 3246 484) data3_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3246 484 (by decide +kernel)) holds3_12)

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_10 2821 909) (Block.part data3_11 0 3246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2821 909 (by decide +kernel)) (Block.ok.part holds3_11 0 3246 (by decide +kernel)))
