module

public import PeakReview.Proofs.Edge16S020.Part00090

/-! Terminal root 16. The kernel checks every transition on 63,014 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 1112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 1112 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_6 1668 1979) data9_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1668 1979 (by decide +kernel)) holds9_7)

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_4 3108 539) (Block.add data9_5 (Block.part data9_6 0 1668)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3108 539 (by decide +kernel)) (Block.ok.add holds9_5 (Block.ok.part holds9_6 0 1668 (by decide +kernel))))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_3 864 2784) (Block.part data9_4 0 3108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 864 2784 (by decide +kernel)) (Block.ok.part holds9_4 0 3108 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 2285 1362) (Block.add data9_2 (Block.part data9_3 0 864)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2285 1362 (by decide +kernel)) (Block.ok.add holds9_2 (Block.ok.part holds9_3 0 864 (by decide +kernel))))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 2285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 2285 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 3122 894) data8_4)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3122 894 (by decide +kernel)) holds8_4)

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2098 1918) (Block.part data8_3 0 3122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2098 1918 (by decide +kernel)) (Block.ok.part holds8_3 0 3122 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1034 2982) (Block.part data8_2 0 2098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1034 2982 (by decide +kernel)) (Block.ok.part holds8_2 0 2098 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1034 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 2242 1034) data7_3)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2242 1034 (by decide +kernel)) holds7_3)

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1126 2150) (Block.part data7_2 0 2242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1126 2150 (by decide +kernel)) (Block.ok.part holds7_2 0 2242 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1126 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1559 1248) data6_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1559 1248 (by decide +kernel)) holds6_2)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1559 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_1 439 2398)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 439 2398 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 439 (by decide +kernel)))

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
