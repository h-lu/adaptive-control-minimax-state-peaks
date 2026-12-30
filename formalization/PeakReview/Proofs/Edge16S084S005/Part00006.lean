module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S084S005.Data

/-! Terminal root 16. The kernel checks every transition on 164,569 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S005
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
  Block.pass (b := (Block.part data9_0 368 393)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 368 393 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 368)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 368 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_1 2379 832)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 2379 832 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_1 1374 1005)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1374 1005 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_1 133 1241)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 133 1241 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_0 2317 893) (Block.part data8_1 0 133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2317 893 (by decide +kernel)) (Block.ok.part holds8_1 0 133 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_0 1433 884)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1433 884 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 643 790)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 643 790 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 643)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 643 (by decide +kernel))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.part data7_6 1821 1854)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 1821 1854 (by decide +kernel))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.part data7_6 233 1588)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 233 1588 (by decide +kernel))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_5 2350 1325) (Block.part data7_6 0 233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2350 1325 (by decide +kernel)) (Block.ok.part holds7_6 0 233 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.part data7_5 686 1664)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_5 686 1664 (by decide +kernel))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_4 2329 1345) (Block.part data7_5 0 686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2329 1345 (by decide +kernel)) (Block.ok.part holds7_5 0 686 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.part data7_4 143 2186)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 143 2186 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_3 1555 2120) (Block.part data7_4 0 143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1555 2120 (by decide +kernel)) (Block.ok.part holds7_4 0 143 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_2 3104 570) (Block.part data7_3 0 1555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3104 570 (by decide +kernel)) (Block.ok.part holds7_3 0 1555 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_2 1050 2054)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1050 2054 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_1 2826 849) (Block.part data7_2 0 1050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2826 849 (by decide +kernel)) (Block.ok.part holds7_2 0 1050 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 901 1925)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 901 1925 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 2916 758) (Block.part data7_1 0 901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2916 758 (by decide +kernel)) (Block.ok.part holds7_1 0 901 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1539 1377)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1539 1377 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1539)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1539 (by decide +kernel))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.part data6_13 1131 2857)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_13 1131 2857 (by decide +kernel))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_12 2346 1642) (Block.part data6_13 0 1131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2346 1642 (by decide +kernel)) (Block.ok.part holds6_13 0 1131 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_11 3573 415) (Block.part data6_12 0 2346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 3573 415 (by decide +kernel)) (Block.ok.part holds6_12 0 2346 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.part data6_11 1005 2568)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_11 1005 2568 (by decide +kernel))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_10 2364 1624) (Block.part data6_11 0 1005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2364 1624 (by decide +kernel)) (Block.ok.part holds6_11 0 1005 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_9 3804 184) (Block.part data6_10 0 2364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 3804 184 (by decide +kernel)) (Block.ok.part holds6_10 0 2364 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.part data6_9 1242 2562)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_9 1242 2562 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_8 2638 1350) (Block.part data6_9 0 1242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 2638 1350 (by decide +kernel)) (Block.ok.part holds6_9 0 1242 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_7 3623 365) (Block.part data6_8 0 2638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 3623 365 (by decide +kernel)) (Block.ok.part holds6_8 0 2638 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.part data6_7 306 3317)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_7 306 3317 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_6 927 3061) (Block.part data6_7 0 306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 927 3061 (by decide +kernel)) (Block.ok.part holds6_7 0 306 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_5 1517 2471) (Block.part data6_6 0 927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1517 2471 (by decide +kernel)) (Block.ok.part holds6_6 0 927 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_4 2182 1806) (Block.part data6_5 0 1517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2182 1806 (by decide +kernel)) (Block.ok.part holds6_5 0 1517 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_3 3072 916) (Block.part data6_4 0 2182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3072 916 (by decide +kernel)) (Block.ok.part holds6_4 0 2182 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_3 5 3067)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 5 3067 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 797 3191) (Block.part data6_3 0 5))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 797 3191 (by decide +kernel)) (Block.ok.part holds6_3 0 5 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 1751 2237) (Block.part data6_2 0 797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1751 2237 (by decide +kernel)) (Block.ok.part holds6_2 0 797 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2895 1093) (Block.part data6_1 0 1751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2895 1093 (by decide +kernel)) (Block.ok.part holds6_1 0 1751 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2895)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2895 (by decide +kernel))
