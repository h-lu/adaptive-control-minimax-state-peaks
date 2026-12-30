module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S092S003.Data

/-! Terminal root 16. The kernel checks every transition on 163,625 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 905 828)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 905 828 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 905)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 905 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 617 1641)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 617 1641 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1422 836) (Block.part data6_1 0 617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1422 836 (by decide +kernel)) (Block.ok.part holds6_1 0 617 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1422)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1422 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_2 940 1875)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 940 1875 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 2074 741) (Block.part data5_2 0 940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2074 741 (by decide +kernel)) (Block.ok.part holds5_2 0 940 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 244 1830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 244 1830 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 1207 1607) (Block.part data5_1 0 244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 1207 1607 (by decide +kernel)) (Block.ok.part holds5_1 0 244 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1207)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1207 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.part data4_4 1182 2251)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 1182 2251 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_3 2255 1177) (Block.part data4_4 0 1182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2255 1177 (by decide +kernel)) (Block.ok.part holds4_4 0 1182 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_2 3366 66) (Block.part data4_3 0 2255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3366 66 (by decide +kernel)) (Block.ok.part holds4_3 0 2255 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.part data4_2 1058 2308)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1058 2308 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 2308 1124) (Block.part data4_2 0 1058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2308 1124 (by decide +kernel)) (Block.ok.part holds4_2 0 1058 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 341 1967)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 341 1967 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 1843 1589) (Block.part data4_1 0 341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 1843 1589 (by decide +kernel)) (Block.ok.part holds4_1 0 341 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1843)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1843 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_7 69 3464)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_7 69 3464 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 3411 122) (Block.add data3_6 (Block.part data3_7 0 69)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 3411 122 (by decide +kernel)) (Block.ok.add holds3_6 (Block.ok.part holds3_7 0 69 (by decide +kernel))))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 3400 133) (Block.part data3_5 0 3411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3400 133 (by decide +kernel)) (Block.ok.part holds3_5 0 3411 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_4 166 3234)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 166 3234 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_3 629 2904) (Block.part data3_4 0 166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 629 2904 (by decide +kernel)) (Block.ok.part holds3_4 0 166 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 1326 2207) (Block.part data3_3 0 629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 1326 2207 (by decide +kernel)) (Block.ok.part holds3_3 0 629 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 2059 1474) (Block.part data3_2 0 1326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2059 1474 (by decide +kernel)) (Block.ok.part holds3_2 0 1326 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2852 680) (Block.part data3_1 0 2059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2852 680 (by decide +kernel)) (Block.ok.part holds3_1 0 2059 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2852)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2852 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.part data2_8 180 3760)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_8 180 3760 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 65 3875) (Block.part data2_8 0 180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 65 3875 (by decide +kernel)) (Block.ok.part holds2_8 0 180 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 293 3647) (Block.part data2_7 0 65))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 293 3647 (by decide +kernel)) (Block.ok.part holds2_7 0 65 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 583 3357) (Block.part data2_6 0 293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 583 3357 (by decide +kernel)) (Block.ok.part holds2_6 0 293 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1023 2917) (Block.part data2_5 0 583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1023 2917 (by decide +kernel)) (Block.ok.part holds2_5 0 583 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1562 2378) (Block.part data2_4 0 1023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1562 2378 (by decide +kernel)) (Block.ok.part holds2_4 0 1023 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2119 1821) (Block.part data2_3 0 1562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2119 1821 (by decide +kernel)) (Block.ok.part holds2_3 0 1562 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2654 1286) (Block.part data2_2 0 2119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2654 1286 (by decide +kernel)) (Block.ok.part holds2_2 0 2119 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3287 653) (Block.part data2_1 0 2654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3287 653 (by decide +kernel)) (Block.ok.part holds2_1 0 2654 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3287)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3287 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_9 333 3696)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_9 333 3696 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 313 3715) (Block.part data1_9 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 313 3715 (by decide +kernel)) (Block.ok.part holds1_9 0 333 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 431 3598) (Block.part data1_8 0 313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 431 3598 (by decide +kernel)) (Block.ok.part holds1_8 0 313 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 726 3302) (Block.part data1_7 0 431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 726 3302 (by decide +kernel)) (Block.ok.part holds1_7 0 431 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 1145 2884) (Block.part data1_6 0 726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1145 2884 (by decide +kernel)) (Block.ok.part holds1_6 0 726 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 1594 2434) (Block.part data1_5 0 1145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1594 2434 (by decide +kernel)) (Block.ok.part holds1_5 0 1145 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 2139 1890) (Block.part data1_4 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2139 1890 (by decide +kernel)) (Block.ok.part holds1_4 0 1594 (by decide +kernel)))
