module

public import PeakReview.Proofs.Edge16S029.Part00090

/-! Terminal root 16. The kernel checks every transition on 125,104 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 1930 1871) (Block.part data12_5 0 2240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1930 1871 (by decide +kernel)) (Block.ok.part holds12_5 0 2240 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 1516 2286) (Block.part data12_4 0 1930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 1516 2286 (by decide +kernel)) (Block.ok.part holds12_4 0 1930 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 1125 2676) (Block.part data12_3 0 1516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1125 2676 (by decide +kernel)) (Block.ok.part holds12_3 0 1516 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 642 3159) (Block.part data12_2 0 1125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 642 3159 (by decide +kernel)) (Block.ok.part holds12_2 0 1125 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 642 (by decide +kernel)))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_7 3514 300) data11_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3514 300 (by decide +kernel)) holds11_8)

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_6 3095 719) (Block.part data11_7 0 3514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3095 719 (by decide +kernel)) (Block.ok.part holds11_7 0 3514 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_5 2707 1108) (Block.part data11_6 0 3095))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2707 1108 (by decide +kernel)) (Block.ok.part holds11_6 0 3095 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 2353 1461) (Block.part data11_5 0 2707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2353 1461 (by decide +kernel)) (Block.ok.part holds11_5 0 2707 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 1904 1910) (Block.part data11_4 0 2353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 1904 1910 (by decide +kernel)) (Block.ok.part holds11_4 0 2353 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 1436 2379) (Block.part data11_3 0 1904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 1436 2379 (by decide +kernel)) (Block.ok.part holds11_3 0 1904 (by decide +kernel)))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 759 3055) (Block.part data11_2 0 1436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 759 3055 (by decide +kernel)) (Block.ok.part holds11_2 0 1436 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 759 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 3241 530) data10_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3241 530 (by decide +kernel)) holds10_7)

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 2646 1124) (Block.part data10_6 0 3241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2646 1124 (by decide +kernel)) (Block.ok.part holds10_6 0 3241 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 2082 1689) (Block.part data10_5 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2082 1689 (by decide +kernel)) (Block.ok.part holds10_5 0 2646 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 1502 2269) (Block.part data10_4 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 1502 2269 (by decide +kernel)) (Block.ok.part holds10_4 0 2082 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 1060 2710) (Block.part data10_3 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 1060 2710 (by decide +kernel)) (Block.ok.part holds10_3 0 1502 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 587 3184) (Block.part data10_2 0 1060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 587 3184 (by decide +kernel)) (Block.ok.part holds10_2 0 1060 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 587 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_5 2195 1297) data9_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2195 1297 (by decide +kernel)) holds9_6)

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_4 689 2802) (Block.part data9_5 0 2195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 689 2802 (by decide +kernel)) (Block.ok.part holds9_5 0 2195 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 2839 652) (Block.add data9_3 (Block.part data9_4 0 689)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2839 652 (by decide +kernel)) (Block.ok.add holds9_3 (Block.ok.part holds9_4 0 689 (by decide +kernel))))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 1489 2003) (Block.part data9_2 0 2839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1489 2003 (by decide +kernel)) (Block.ok.part holds9_2 0 2839 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 1489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 1489 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_3 1215 2265) data8_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 1215 2265 (by decide +kernel)) holds8_4)

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 2306 1174) (Block.add data8_2 (Block.part data8_3 0 1215)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2306 1174 (by decide +kernel)) (Block.ok.add holds8_2 (Block.ok.part holds8_3 0 1215 (by decide +kernel))))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 2306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 2306 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1988 1826) data7_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1988 1826 (by decide +kernel)) holds7_2)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1988))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1988 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_1 60 3558)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 60 3558 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 60))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 60 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 data5_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 holds5_1)

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds4_0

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
