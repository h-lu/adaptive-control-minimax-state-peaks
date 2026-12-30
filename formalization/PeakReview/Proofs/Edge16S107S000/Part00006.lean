module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S107S000.Data

/-! Terminal root 16. The kernel checks every transition on 164,842 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 793 1650)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 793 1650 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 793 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_1 2602 1268)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 2602 1268 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_1 1292 1310)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 1292 1310 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_0 3614 256) (Block.part data9_1 0 1292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3614 256 (by decide +kernel)) (Block.ok.part holds9_1 0 1292 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_0 2229 1385)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 2229 1385 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.part data9_0 941 1288)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 941 1288 (by decide +kernel))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 941)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 941 (by decide +kernel))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_5 1244 2128)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 1244 2128 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_4 2225 1146) (Block.part data8_5 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2225 1146 (by decide +kernel)) (Block.ok.part holds8_5 0 1244 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_3 3030 341) (Block.part data8_4 0 2225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3030 341 (by decide +kernel)) (Block.ok.part holds8_4 0 2225 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.part data8_3 417 2613)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 417 2613 (by decide +kernel))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 1272 2099) (Block.part data8_3 0 417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1272 2099 (by decide +kernel)) (Block.ok.part holds8_3 0 417 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 2439 932) (Block.part data8_2 0 1272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2439 932 (by decide +kernel)) (Block.ok.part holds8_2 0 1272 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 302 2137)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 302 2137 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 1667 1704) (Block.part data8_1 0 302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 1667 1704 (by decide +kernel)) (Block.ok.part holds8_1 0 302 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 1667)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 1667 (by decide +kernel))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.part data7_8 1168 2663)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_8 1168 2663 (by decide +kernel))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_7 2157 1674) (Block.part data7_8 0 1168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2157 1674 (by decide +kernel)) (Block.ok.part holds7_8 0 1168 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_6 2810 1020) (Block.part data7_7 0 2157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2810 1020 (by decide +kernel)) (Block.ok.part holds7_7 0 2157 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_5 3239 592) (Block.part data7_6 0 2810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3239 592 (by decide +kernel)) (Block.ok.part holds7_6 0 2810 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_4 3802 28) (Block.part data7_5 0 3239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3802 28 (by decide +kernel)) (Block.ok.part holds7_5 0 3239 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_4 673 3129)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 673 3129 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_3 1607 2224) (Block.part data7_4 0 673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1607 2224 (by decide +kernel)) (Block.ok.part holds7_4 0 673 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_2 2761 1069) (Block.part data7_3 0 1607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2761 1069 (by decide +kernel)) (Block.ok.part holds7_3 0 1607 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 3793 38) (Block.part data7_2 0 2761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3793 38 (by decide +kernel)) (Block.ok.part holds7_2 0 2761 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 1078 2715)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1078 2715 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2263 1567) (Block.part data7_1 0 1078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2263 1567 (by decide +kernel)) (Block.ok.part holds7_1 0 1078 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2263)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2263 (by decide +kernel))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.part data6_11 981 2961)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_11 981 2961 (by decide +kernel))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_10 1898 2044) (Block.part data6_11 0 981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1898 2044 (by decide +kernel)) (Block.ok.part holds6_11 0 981 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_9 2702 1240) (Block.part data6_10 0 1898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 2702 1240 (by decide +kernel)) (Block.ok.part holds6_10 0 1898 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_8 3456 486) (Block.part data6_9 0 2702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 3456 486 (by decide +kernel)) (Block.ok.part holds6_9 0 2702 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.part data6_8 322 3134)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_8 322 3134 (by decide +kernel))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_7 1004 2938) (Block.part data6_8 0 322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1004 2938 (by decide +kernel)) (Block.ok.part holds6_8 0 322 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_6 1578 2363) (Block.part data6_7 0 1004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 1578 2363 (by decide +kernel)) (Block.ok.part holds6_7 0 1004 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_5 2170 1772) (Block.part data6_6 0 1578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2170 1772 (by decide +kernel)) (Block.ok.part holds6_6 0 1578 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_4 2850 1092) (Block.part data6_5 0 2170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2850 1092 (by decide +kernel)) (Block.ok.part holds6_5 0 2170 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_3 3516 426) (Block.part data6_4 0 2850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3516 426 (by decide +kernel)) (Block.ok.part holds6_4 0 2850 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_3 127 3389)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 127 3389 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 751 3191) (Block.part data6_3 0 127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 751 3191 (by decide +kernel)) (Block.ok.part holds6_3 0 127 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 1560 2382) (Block.part data6_2 0 751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1560 2382 (by decide +kernel)) (Block.ok.part holds6_2 0 751 (by decide +kernel)))
