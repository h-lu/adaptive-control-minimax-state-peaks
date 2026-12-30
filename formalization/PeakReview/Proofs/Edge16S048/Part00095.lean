module

public import PeakReview.Proofs.Edge16S048.Part00090

/-! Terminal root 16. The kernel checks every transition on 94,711 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 900 2847) (Block.part data11_2 0 1803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 900 2847 (by decide +kernel)) (Block.ok.part holds11_2 0 1803 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 900 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_8 3204 661) data10_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3204 661 (by decide +kernel)) holds10_9)

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_7 2287 1578) (Block.part data10_8 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 2287 1578 (by decide +kernel)) (Block.ok.part holds10_8 0 3204 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_6 1320 2545) (Block.part data10_7 0 2287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 1320 2545 (by decide +kernel)) (Block.ok.part holds10_7 0 2287 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_5 376 3489) (Block.part data10_6 0 1320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 376 3489 (by decide +kernel)) (Block.ok.part holds10_6 0 1320 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 3176 689) (Block.add data10_4 (Block.part data10_5 0 376)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3176 689 (by decide +kernel)) (Block.ok.add holds10_4 (Block.ok.part holds10_5 0 376 (by decide +kernel))))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 2129 1736) (Block.part data10_3 0 3176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2129 1736 (by decide +kernel)) (Block.ok.part holds10_3 0 3176 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 1105 2760) (Block.part data10_2 0 2129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1105 2760 (by decide +kernel)) (Block.ok.part holds10_2 0 2129 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 1105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 1105 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_6 1655 1903) data9_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1655 1903 (by decide +kernel)) holds9_7)

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_4 3098 459) (Block.add data9_5 (Block.part data9_6 0 1655)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3098 459 (by decide +kernel)) (Block.ok.add holds9_5 (Block.ok.part holds9_6 0 1655 (by decide +kernel))))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_3 956 2602) (Block.part data9_4 0 3098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 956 2602 (by decide +kernel)) (Block.ok.part holds9_4 0 3098 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 2264 1294) (Block.add data9_2 (Block.part data9_3 0 956)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2264 1294 (by decide +kernel)) (Block.ok.add holds9_2 (Block.ok.part holds9_3 0 956 (by decide +kernel))))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 2264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 2264 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 3114 799) data8_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3114 799 (by decide +kernel)) holds8_4)

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2104 1809) (Block.part data8_3 0 3114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2104 1809 (by decide +kernel)) (Block.ok.part holds8_3 0 3114 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1086 2827) (Block.part data8_2 0 2104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1086 2827 (by decide +kernel)) (Block.ok.part holds8_2 0 2104 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1086 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 2242 924) data7_3)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2242 924 (by decide +kernel)) holds7_3)

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1167 1999) (Block.part data7_2 0 2242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1167 1999 (by decide +kernel)) (Block.ok.part holds7_2 0 2242 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1167 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1580 1129) data6_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1580 1129 (by decide +kernel)) holds6_2)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1580 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_1 55 2842)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 55 2842 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 55))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 55 (by decide +kernel)))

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
