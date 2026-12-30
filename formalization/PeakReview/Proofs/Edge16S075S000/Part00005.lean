module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S075S000.Data

/-! Terminal root 16. The kernel checks every transition on 130,401 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 760 482)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 760 482 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 760)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 760 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1079 1485)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1079 1485 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 2454 109) (Block.part data4_1 0 1079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2454 109 (by decide +kernel)) (Block.ok.part holds4_1 0 1079 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1484 970)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1484 970 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1484)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1484 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_3 1567 2178)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 1567 2178 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 2788 956) (Block.part data3_3 0 1567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2788 956 (by decide +kernel)) (Block.ok.part holds3_3 0 1567 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 423 2365)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 423 2365 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 2368 1377) (Block.part data3_2 0 423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2368 1377 (by decide +kernel)) (Block.ok.part holds3_2 0 423 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 556 1812)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 556 1812 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 1909 1835) (Block.part data3_1 0 556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 1909 1835 (by decide +kernel)) (Block.ok.part holds3_1 0 556 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1909)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1909 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.part data2_6 1202 2457)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_6 1202 2457 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_5 2063 1595) (Block.part data2_6 0 1202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2063 1595 (by decide +kernel)) (Block.ok.part holds2_6 0 1202 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_4 2853 805) (Block.part data2_5 0 2063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2853 805 (by decide +kernel)) (Block.ok.part holds2_5 0 2063 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_4 92 2761)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_4 92 2761 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_3 1029 2630) (Block.part data2_4 0 92))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1029 2630 (by decide +kernel)) (Block.ok.part holds2_4 0 92 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 2101 1557) (Block.part data2_3 0 1029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2101 1557 (by decide +kernel)) (Block.ok.part holds2_3 0 1029 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_1 3493 165) (Block.part data2_2 0 2101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3493 165 (by decide +kernel)) (Block.ok.part holds2_2 0 2101 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.part data2_1 1123 2370)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 1123 2370 (by decide +kernel))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2366 1292) (Block.part data2_1 0 1123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2366 1292 (by decide +kernel)) (Block.ok.part holds2_1 0 1123 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2366)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2366 (by decide +kernel))

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.part data1_9 732 3107)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_9 732 3107 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_8 1174 2665) (Block.part data1_9 0 732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1174 2665 (by decide +kernel)) (Block.ok.part holds1_9 0 732 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 1523 2316) (Block.part data1_8 0 1174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1523 2316 (by decide +kernel)) (Block.ok.part holds1_8 0 1174 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_6 1889 1950) (Block.part data1_7 0 1523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1889 1950 (by decide +kernel)) (Block.ok.part holds1_7 0 1523 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_5 2341 1498) (Block.part data1_6 0 1889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2341 1498 (by decide +kernel)) (Block.ok.part holds1_6 0 1889 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 2682 1157) (Block.part data1_5 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2682 1157 (by decide +kernel)) (Block.ok.part holds1_5 0 2341 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 3296 543) (Block.part data1_4 0 2682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3296 543 (by decide +kernel)) (Block.ok.part holds1_4 0 2682 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_3 411 2885)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 411 2885 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1218 2621) (Block.part data1_3 0 411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1218 2621 (by decide +kernel)) (Block.ok.part holds1_3 0 411 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1964 1875) (Block.part data1_2 0 1218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1964 1875 (by decide +kernel)) (Block.ok.part holds1_2 0 1218 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2897 941) (Block.part data1_1 0 1964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2897 941 (by decide +kernel)) (Block.ok.part holds1_1 0 1964 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2897)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2897 (by decide +kernel))
