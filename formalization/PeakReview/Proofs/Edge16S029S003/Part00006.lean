module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S029S003.Data

/-! Terminal root 16. The kernel checks every transition on 166,220 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 160 153)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 160 153 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 160)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 160 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_1 1626 704)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1626 704 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_1 1077 549)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1077 549 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_1 499 578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 499 578 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_0 2123 207) (Block.part data5_1 0 499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2123 207 (by decide +kernel)) (Block.ok.part holds5_1 0 499 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1295 828)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1295 828 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 578 717)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 578 717 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 578 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_6 1789 2009)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_6 1789 2009 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_5 3758 40) (Block.part data4_6 0 1789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3758 40 (by decide +kernel)) (Block.ok.part holds4_6 0 1789 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.part data4_5 1967 1791)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 1967 1791 (by decide +kernel))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.part data4_5 256 1711)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 256 1711 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_4 2332 1466) (Block.part data4_5 0 256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2332 1466 (by decide +kernel)) (Block.ok.part holds4_5 0 256 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_4 483 1849)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 483 1849 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_3 2386 1412) (Block.part data4_4 0 483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2386 1412 (by decide +kernel)) (Block.ok.part holds4_4 0 483 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_3 296 2090)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 296 2090 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_2 1911 1887) (Block.part data4_3 0 296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1911 1887 (by decide +kernel)) (Block.ok.part holds4_3 0 296 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 3592 206) (Block.part data4_2 0 1911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3592 206 (by decide +kernel)) (Block.ok.part holds4_2 0 1911 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1588 2004)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1588 2004 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 3643 155) (Block.part data4_1 0 1588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3643 155 (by decide +kernel)) (Block.ok.part holds4_1 0 1588 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1932 1711)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1932 1711 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1932)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1932 (by decide +kernel))

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.part data3_13 639 3320)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_13 639 3320 (by decide +kernel))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_12 1397 2562) (Block.part data3_13 0 639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 1397 2562 (by decide +kernel)) (Block.ok.part holds3_13 0 639 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_11 2233 1726) (Block.part data3_12 0 1397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 2233 1726 (by decide +kernel)) (Block.ok.part holds3_12 0 1397 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_10 3051 907) (Block.part data3_11 0 2233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 3051 907 (by decide +kernel)) (Block.ok.part holds3_11 0 2233 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_9 3806 153) (Block.part data3_10 0 3051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 3806 153 (by decide +kernel)) (Block.ok.part holds3_10 0 3051 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.part data3_9 503 3303)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_9 503 3303 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_8 1132 2827) (Block.part data3_9 0 503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1132 2827 (by decide +kernel)) (Block.ok.part holds3_9 0 503 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_7 1742 2216) (Block.part data3_8 0 1132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1742 2216 (by decide +kernel)) (Block.ok.part holds3_8 0 1132 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_6 2286 1673) (Block.part data3_7 0 1742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2286 1673 (by decide +kernel)) (Block.ok.part holds3_7 0 1742 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 2744 1215) (Block.part data3_6 0 2286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2744 1215 (by decide +kernel)) (Block.ok.part holds3_6 0 2286 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 3102 857) (Block.part data3_5 0 2744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3102 857 (by decide +kernel)) (Block.ok.part holds3_5 0 2744 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 3566 392) (Block.part data3_4 0 3102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3566 392 (by decide +kernel)) (Block.ok.part holds3_4 0 3102 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_3 291 3275)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 291 3275 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 1028 2931) (Block.part data3_3 0 291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1028 2931 (by decide +kernel)) (Block.ok.part holds3_3 0 291 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 2027 1932) (Block.part data3_2 0 1028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2027 1932 (by decide +kernel)) (Block.ok.part holds3_2 0 1028 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3024 934) (Block.part data3_1 0 2027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3024 934 (by decide +kernel)) (Block.ok.part holds3_1 0 2027 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3024)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3024 (by decide +kernel))

theorem holds1_15 : Block.ok 16 data1_15 :=
  Block.pass (b := (Block.add (Block.part data2_15 3716 239) data2_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_15 3716 239 (by decide +kernel)) holds2_16)

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_14 3371 585) (Block.part data2_15 0 3716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 3371 585 (by decide +kernel)) (Block.ok.part holds2_15 0 3716 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_13 3184 771) (Block.part data2_14 0 3371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3184 771 (by decide +kernel)) (Block.ok.part holds2_14 0 3371 (by decide +kernel)))
