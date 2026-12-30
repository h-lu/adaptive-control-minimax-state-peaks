module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S078S001.Data

/-! Terminal root 16. The kernel checks every transition on 162,947 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078S001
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

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 799 801)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 799 801 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 799)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 799 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_1 1839 1804)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 1839 1804 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_1 252 1587)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 252 1587 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_0 2577 1065) (Block.part data6_1 0 252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2577 1065 (by decide +kernel)) (Block.ok.part holds6_1 0 252 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 1223 1354)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 1223 1354 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1223)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1223 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.part data5_4 1036 2395)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 1036 2395 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_3 2182 1249) (Block.part data5_4 0 1036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2182 1249 (by decide +kernel)) (Block.ok.part holds5_4 0 1036 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_3 102 2080)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 102 2080 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_2 1504 1927) (Block.part data5_3 0 102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1504 1927 (by decide +kernel)) (Block.ok.part holds5_3 0 102 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 2956 475) (Block.part data5_2 0 1504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2956 475 (by decide +kernel)) (Block.ok.part holds5_2 0 1504 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 860 2096)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 860 2096 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2184 1247) (Block.part data5_1 0 860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2184 1247 (by decide +kernel)) (Block.ok.part holds5_1 0 860 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2184)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2184 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.part data4_7 358 3609)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 358 3609 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_6 874 3092) (Block.part data4_7 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 874 3092 (by decide +kernel)) (Block.ok.part holds4_7 0 358 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_5 1698 2269) (Block.part data4_6 0 874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1698 2269 (by decide +kernel)) (Block.ok.part holds4_6 0 874 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_4 2447 1519) (Block.part data4_5 0 1698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2447 1519 (by decide +kernel)) (Block.ok.part holds4_5 0 1698 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_3 3224 743) (Block.part data4_4 0 2447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3224 743 (by decide +kernel)) (Block.ok.part holds4_4 0 2447 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_3 195 3029)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 195 3029 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 1067 2899) (Block.part data4_3 0 195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1067 2899 (by decide +kernel)) (Block.ok.part holds4_3 0 195 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 1942 2025) (Block.part data4_2 0 1067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1942 2025 (by decide +kernel)) (Block.ok.part holds4_2 0 1067 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3016 950) (Block.part data4_1 0 1942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3016 950 (by decide +kernel)) (Block.ok.part holds4_1 0 1942 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3016)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3016 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_8 3340 440) data3_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3340 440 (by decide +kernel)) holds3_9)

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_7 3146 635) (Block.part data3_8 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3146 635 (by decide +kernel)) (Block.ok.part holds3_8 0 3340 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_6 2986 794) (Block.part data3_7 0 3146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2986 794 (by decide +kernel)) (Block.ok.part holds3_7 0 3146 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_5 3022 758) (Block.part data3_6 0 2986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3022 758 (by decide +kernel)) (Block.ok.part holds3_6 0 2986 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_4 3026 755) (Block.part data3_5 0 3022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3026 755 (by decide +kernel)) (Block.ok.part holds3_5 0 3022 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 3121 659) (Block.part data3_4 0 3026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3121 659 (by decide +kernel)) (Block.ok.part holds3_4 0 3026 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 3414 367) (Block.part data3_3 0 3121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 3414 367 (by decide +kernel)) (Block.ok.part holds3_3 0 3121 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 3462 318) (Block.part data3_2 0 3414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3462 318 (by decide +kernel)) (Block.ok.part holds3_2 0 3414 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 3661 119) (Block.part data3_1 0 3462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3661 119 (by decide +kernel)) (Block.ok.part holds3_1 0 3462 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 3661)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 3661 (by decide +kernel))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_8 3758 161) data2_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3758 161 (by decide +kernel)) holds2_9)

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_7 3862 58) (Block.part data2_8 0 3758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3862 58 (by decide +kernel)) (Block.ok.part holds2_8 0 3758 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_7 270 3592)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_7 270 3592 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 638 3281) (Block.part data2_7 0 270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 638 3281 (by decide +kernel)) (Block.ok.part holds2_7 0 270 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 945 2975) (Block.part data2_6 0 638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 945 2975 (by decide +kernel)) (Block.ok.part holds2_6 0 638 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1249 2670) (Block.part data2_5 0 945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1249 2670 (by decide +kernel)) (Block.ok.part holds2_5 0 945 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1660 2260) (Block.part data2_4 0 1249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1660 2260 (by decide +kernel)) (Block.ok.part holds2_4 0 1249 (by decide +kernel)))
