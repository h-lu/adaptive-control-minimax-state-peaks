module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S000.Data

/-! Terminal root 16. The kernel checks every transition on 159,934 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S000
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
  Block.pass (b := (Block.part data9_0 1172 891)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 1172 891 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1172)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1172 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 1229 2255)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1229 2255 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2026 1457) (Block.part data8_1 0 1229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2026 1457 (by decide +kernel)) (Block.ok.part holds8_1 0 1229 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2026)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2026 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_2 1909 2118)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 1909 2118 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_1 3891 136) (Block.part data7_2 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3891 136 (by decide +kernel)) (Block.ok.part holds7_2 0 1909 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 1818 2073)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1818 2073 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_0 3542 484) (Block.part data7_1 0 1818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3542 484 (by decide +kernel)) (Block.ok.part holds7_1 0 1818 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1584 1958)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1584 1958 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1584)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1584 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_5 296 3186)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 296 3186 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_4 677 2804) (Block.part data6_5 0 296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 677 2804 (by decide +kernel)) (Block.ok.part holds6_5 0 296 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_3 834 2648) (Block.part data6_4 0 677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 834 2648 (by decide +kernel)) (Block.ok.part holds6_4 0 677 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 866 2615) (Block.part data6_3 0 834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 866 2615 (by decide +kernel)) (Block.ok.part holds6_3 0 834 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 1303 2179) (Block.part data6_2 0 866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1303 2179 (by decide +kernel)) (Block.ok.part holds6_2 0 866 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2233 1248) (Block.part data6_1 0 1303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2233 1248 (by decide +kernel)) (Block.ok.part holds6_1 0 1303 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2233)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2233 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_6 306 3493)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_6 306 3493 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 603 3196) (Block.part data5_6 0 306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 603 3196 (by decide +kernel)) (Block.ok.part holds5_6 0 306 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 739 3060) (Block.part data5_5 0 603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 739 3060 (by decide +kernel)) (Block.ok.part holds5_5 0 603 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 912 2887) (Block.part data5_4 0 739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 912 2887 (by decide +kernel)) (Block.ok.part holds5_4 0 739 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 1309 2490) (Block.part data5_3 0 912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1309 2490 (by decide +kernel)) (Block.ok.part holds5_3 0 912 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1824 1975) (Block.part data5_2 0 1309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1824 1975 (by decide +kernel)) (Block.ok.part holds5_2 0 1309 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2651 1147) (Block.part data5_1 0 1824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2651 1147 (by decide +kernel)) (Block.ok.part holds5_1 0 1824 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2651)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2651 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_7 194 3450)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 194 3450 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 432 3211) (Block.part data4_7 0 194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 432 3211 (by decide +kernel)) (Block.ok.part holds4_7 0 194 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 603 3041) (Block.part data4_6 0 432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 603 3041 (by decide +kernel)) (Block.ok.part holds4_6 0 432 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 772 2871) (Block.part data4_5 0 603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 772 2871 (by decide +kernel)) (Block.ok.part holds4_5 0 603 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 1019 2624) (Block.part data4_4 0 772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1019 2624 (by decide +kernel)) (Block.ok.part holds4_4 0 772 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1590 2054) (Block.part data4_3 0 1019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1590 2054 (by decide +kernel)) (Block.ok.part holds4_3 0 1019 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 2178 1465) (Block.part data4_2 0 1590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2178 1465 (by decide +kernel)) (Block.ok.part holds4_2 0 1590 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2777 866) (Block.part data4_1 0 2178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2777 866 (by decide +kernel)) (Block.ok.part holds4_1 0 2178 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2777)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2777 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_7 3722 105) data3_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3722 105 (by decide +kernel)) holds3_8)

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_6 3650 177) (Block.part data3_7 0 3722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3650 177 (by decide +kernel)) (Block.ok.part holds3_7 0 3722 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 3698 129) (Block.part data3_6 0 3650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3698 129 (by decide +kernel)) (Block.ok.part holds3_6 0 3650 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_5 58 3640)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 58 3640 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 393 3433) (Block.part data3_5 0 58))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 393 3433 (by decide +kernel)) (Block.ok.part holds3_5 0 58 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 942 2885) (Block.part data3_4 0 393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 942 2885 (by decide +kernel)) (Block.ok.part holds3_4 0 393 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 1562 2265) (Block.part data3_3 0 942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1562 2265 (by decide +kernel)) (Block.ok.part holds3_3 0 942 (by decide +kernel)))
