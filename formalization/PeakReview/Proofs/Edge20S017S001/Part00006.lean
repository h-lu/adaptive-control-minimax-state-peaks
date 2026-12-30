module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S017S001.Data

/-! Terminal root 20. The kernel checks every transition on 165,302 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds13_0 : Block.ok 20 data13_0 :=
  Block.pass (b := Block.empty) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 20 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.part data8_0 1382 1637)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 1382 1637 (by decide +kernel))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1382)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1382 (by decide +kernel))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.part data7_1 1031 1856)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1031 1856 (by decide +kernel))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 1979 908) (Block.part data7_1 0 1031))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 1979 908 (by decide +kernel)) (Block.ok.part holds7_1 0 1031 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1979)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1979 (by decide +kernel))

theorem holds5_5 : Block.ok 20 data5_5 :=
  Block.pass (b := (Block.part data6_2 2247 1358)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 2247 1358 (by decide +kernel))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_1 3511 94) (Block.part data6_2 0 2247))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3511 94 (by decide +kernel)) (Block.ok.part holds6_2 0 2247 (by decide +kernel)))

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.part data6_1 1537 1974)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 1537 1974 (by decide +kernel))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.part data6_1 13 1524)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 13 1524 (by decide +kernel))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1935 1669) (Block.part data6_1 0 13))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1935 1669 (by decide +kernel)) (Block.ok.part holds6_1 0 13 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1935)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1935 (by decide +kernel))

theorem holds4_7 : Block.ok 20 data4_7 :=
  Block.pass (b := (Block.part data5_5 1139 2718)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 1139 2718 (by decide +kernel))

theorem holds4_6 : Block.ok 20 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 1883 1973) (Block.part data5_5 0 1139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1883 1973 (by decide +kernel)) (Block.ok.part holds5_5 0 1139 (by decide +kernel)))

theorem holds4_5 : Block.ok 20 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_3 2527 1330) (Block.part data5_4 0 1883))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2527 1330 (by decide +kernel)) (Block.ok.part holds5_4 0 1883 (by decide +kernel)))

theorem holds4_4 : Block.ok 20 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 3239 617) (Block.part data5_3 0 2527))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3239 617 (by decide +kernel)) (Block.ok.part holds5_3 0 2527 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.part data5_2 256 2983)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 256 2983 (by decide +kernel))

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 1473 2384) (Block.part data5_2 0 256))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1473 2384 (by decide +kernel)) (Block.ok.part holds5_2 0 256 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2702 1154) (Block.part data5_1 0 1473))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2702 1154 (by decide +kernel)) (Block.ok.part holds5_1 0 1473 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2702)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2702 (by decide +kernel))

theorem holds3_9 : Block.ok 20 data3_9 :=
  Block.pass (b := (Block.part data4_7 979 2953)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 979 2953 (by decide +kernel))

theorem holds3_8 : Block.ok 20 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 1878 2054) (Block.part data4_7 0 979))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1878 2054 (by decide +kernel)) (Block.ok.part holds4_7 0 979 (by decide +kernel)))

theorem holds3_7 : Block.ok 20 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 2508 1424) (Block.part data4_6 0 1878))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2508 1424 (by decide +kernel)) (Block.ok.part holds4_6 0 1878 (by decide +kernel)))

theorem holds3_6 : Block.ok 20 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 2759 1173) (Block.part data4_5 0 2508))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2759 1173 (by decide +kernel)) (Block.ok.part holds4_5 0 2508 (by decide +kernel)))

theorem holds3_5 : Block.ok 20 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 3011 921) (Block.part data4_4 0 2759))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3011 921 (by decide +kernel)) (Block.ok.part holds4_4 0 2759 (by decide +kernel)))

theorem holds3_4 : Block.ok 20 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 3403 529) (Block.part data4_3 0 3011))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3403 529 (by decide +kernel)) (Block.ok.part holds4_3 0 3011 (by decide +kernel)))

theorem holds3_3 : Block.ok 20 data3_3 :=
  Block.pass (b := (Block.part data4_2 174 3229)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 174 3229 (by decide +kernel))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 1262 2670) (Block.part data4_2 0 174))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1262 2670 (by decide +kernel)) (Block.ok.part holds4_2 0 174 (by decide +kernel)))

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2374 1558) (Block.part data4_1 0 1262))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2374 1558 (by decide +kernel)) (Block.ok.part holds4_1 0 1262 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2374)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2374 (by decide +kernel))

theorem holds2_10 : Block.ok 20 data2_10 :=
  Block.pass (b := (Block.part data3_9 505 3460)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_9 505 3460 (by decide +kernel))

theorem holds2_9 : Block.ok 20 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 1245 2720) (Block.part data3_9 0 505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1245 2720 (by decide +kernel)) (Block.ok.part holds3_9 0 505 (by decide +kernel)))

theorem holds2_8 : Block.ok 20 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 1781 2184) (Block.part data3_8 0 1245))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1781 2184 (by decide +kernel)) (Block.ok.part holds3_8 0 1245 (by decide +kernel)))

theorem holds2_7 : Block.ok 20 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 2131 1834) (Block.part data3_7 0 1781))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2131 1834 (by decide +kernel)) (Block.ok.part holds3_7 0 1781 (by decide +kernel)))

theorem holds2_6 : Block.ok 20 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 2163 1802) (Block.part data3_6 0 2131))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2163 1802 (by decide +kernel)) (Block.ok.part holds3_6 0 2131 (by decide +kernel)))

theorem holds2_5 : Block.ok 20 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 1980 1985) (Block.part data3_5 0 2163))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1980 1985 (by decide +kernel)) (Block.ok.part holds3_5 0 2163 (by decide +kernel)))

theorem holds2_4 : Block.ok 20 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 1964 2001) (Block.part data3_4 0 1980))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1964 2001 (by decide +kernel)) (Block.ok.part holds3_4 0 1980 (by decide +kernel)))

theorem holds2_3 : Block.ok 20 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 2177 1788) (Block.part data3_3 0 1964))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2177 1788 (by decide +kernel)) (Block.ok.part holds3_3 0 1964 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 2607 1358) (Block.part data3_2 0 2177))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2607 1358 (by decide +kernel)) (Block.ok.part holds3_2 0 2177 (by decide +kernel)))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3117 847) (Block.part data3_1 0 2607))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3117 847 (by decide +kernel)) (Block.ok.part holds3_1 0 2607 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3117)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3117 (by decide +kernel))

theorem holds1_11 : Block.ok 20 data1_11 :=
  Block.pass (b := (Block.part data2_10 358 3625)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_10 358 3625 (by decide +kernel))
