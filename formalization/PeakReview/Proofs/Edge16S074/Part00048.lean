module

public import PeakReview.Proofs.Edge16S074.Part00041

/-! Terminal root 16. The kernel checks every transition on 143,201 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S074
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 269 3484) (Block.part data12_5 0 502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 269 3484 (by decide +kernel)) (Block.ok.part holds12_5 0 502 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_2 3741 11) (Block.add data12_3 (Block.part data12_4 0 269)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 3741 11 (by decide +kernel)) (Block.ok.add holds12_3 (Block.ok.part holds12_4 0 269 (by decide +kernel))))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_1 3691 62) (Block.part data12_2 0 3741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 3691 62 (by decide +kernel)) (Block.ok.part holds12_2 0 3741 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 3693 59) (Block.part data12_1 0 3691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3693 59 (by decide +kernel)) (Block.ok.part holds12_1 0 3691 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 3693)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 3693 (by decide +kernel))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.part data11_10 6 3837)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_10 6 3837 (by decide +kernel))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_8 3697 146) (Block.add data11_9 (Block.part data11_10 0 6)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3697 146 (by decide +kernel)) (Block.ok.add holds11_9 (Block.ok.part holds11_10 0 6 (by decide +kernel))))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_7 3391 452) (Block.part data11_8 0 3697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3391 452 (by decide +kernel)) (Block.ok.part holds11_8 0 3697 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_6 3054 789) (Block.part data11_7 0 3391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3054 789 (by decide +kernel)) (Block.ok.part holds11_7 0 3391 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_5 2592 1251) (Block.part data11_6 0 3054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2592 1251 (by decide +kernel)) (Block.ok.part holds11_6 0 3054 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 2057 1786) (Block.part data11_5 0 2592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2057 1786 (by decide +kernel)) (Block.ok.part holds11_5 0 2592 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 1517 2326) (Block.part data11_4 0 2057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 1517 2326 (by decide +kernel)) (Block.ok.part holds11_4 0 2057 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 1006 2837) (Block.part data11_3 0 1517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1006 2837 (by decide +kernel)) (Block.ok.part holds11_3 0 1517 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 503 3340) (Block.part data11_2 0 1006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 503 3340 (by decide +kernel)) (Block.ok.part holds11_2 0 1006 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 503 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_8 3027 687) data10_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3027 687 (by decide +kernel)) holds10_9)

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_7 2248 1467) (Block.part data10_8 0 3027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 2248 1467 (by decide +kernel)) (Block.ok.part holds10_8 0 3027 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_6 1410 2304) (Block.part data10_7 0 2248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 1410 2304 (by decide +kernel)) (Block.ok.part holds10_7 0 2248 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_5 502 3212) (Block.part data10_6 0 1410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 502 3212 (by decide +kernel)) (Block.ok.part holds10_6 0 1410 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 3254 460) (Block.add data10_4 (Block.part data10_5 0 502)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3254 460 (by decide +kernel)) (Block.ok.add holds10_4 (Block.ok.part holds10_5 0 502 (by decide +kernel))))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 2187 1528) (Block.part data10_3 0 3254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2187 1528 (by decide +kernel)) (Block.ok.part holds10_3 0 3254 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 1128 2586) (Block.part data10_2 0 2187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1128 2586 (by decide +kernel)) (Block.ok.part holds10_2 0 2187 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 1128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 1128 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_6 1604 1956) data9_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1604 1956 (by decide +kernel)) holds9_7)

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_4 3115 445) (Block.add data9_5 (Block.part data9_6 0 1604)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3115 445 (by decide +kernel)) (Block.ok.add holds9_5 (Block.ok.part holds9_6 0 1604 (by decide +kernel))))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_3 994 2567) (Block.part data9_4 0 3115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 994 2567 (by decide +kernel)) (Block.ok.part holds9_4 0 3115 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 2352 1209) (Block.add data9_2 (Block.part data9_3 0 994)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2352 1209 (by decide +kernel)) (Block.ok.add holds9_2 (Block.ok.part holds9_3 0 994 (by decide +kernel))))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 2352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 2352 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 3079 839) data8_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3079 839 (by decide +kernel)) holds8_4)

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2175 1743) (Block.part data8_3 0 3079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2175 1743 (by decide +kernel)) (Block.ok.part holds8_3 0 3079 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1160 2758) (Block.part data8_2 0 2175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1160 2758 (by decide +kernel)) (Block.ok.part holds8_2 0 2175 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1160 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 2348 875) data7_3)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2348 875 (by decide +kernel)) holds7_3)

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1288 1936) (Block.part data7_2 0 2348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1288 1936 (by decide +kernel)) (Block.ok.part holds7_2 0 2348 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1288 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1560 1239) data6_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1560 1239 (by decide +kernel)) holds6_2)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1560 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_1 28 2835)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 28 2835 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 28))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 28 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 data4_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 holds4_1)

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := data3_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := data2_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := data1_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds1_0
