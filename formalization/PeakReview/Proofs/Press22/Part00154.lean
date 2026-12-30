module

public import PeakReview.Proofs.Press22.Part00147

/-! Terminal root 22. The kernel checks every transition on 132,081 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_0 : Block.ok 22 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 999))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 999 (by decide +kernel)))

theorem holds19_12 : Block.ok 22 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_16 2582 1312) data20_17)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2582 1312 (by decide +kernel)) holds20_17)

theorem holds19_11 : Block.ok 22 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_15 1232 2662) (Block.part data20_16 0 2582))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1232 2662 (by decide +kernel)) (Block.ok.part holds20_16 0 2582 (by decide +kernel)))

theorem holds19_10 : Block.ok 22 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_13 3610 284) (Block.add data20_14 (Block.part data20_15 0 1232)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 3610 284 (by decide +kernel)) (Block.ok.add holds20_14 (Block.ok.part holds20_15 0 1232 (by decide +kernel))))

theorem holds19_9 : Block.ok 22 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_12 2324 1570) (Block.part data20_13 0 3610))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2324 1570 (by decide +kernel)) (Block.ok.part holds20_13 0 3610 (by decide +kernel)))

theorem holds19_8 : Block.ok 22 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_11 971 2923) (Block.part data20_12 0 2324))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 971 2923 (by decide +kernel)) (Block.ok.part holds20_12 0 2324 (by decide +kernel)))

theorem holds19_7 : Block.ok 22 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_9 3339 555) (Block.add data20_10 (Block.part data20_11 0 971)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3339 555 (by decide +kernel)) (Block.ok.add holds20_10 (Block.ok.part holds20_11 0 971 (by decide +kernel))))

theorem holds19_6 : Block.ok 22 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_8 1795 2099) (Block.part data20_9 0 3339))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1795 2099 (by decide +kernel)) (Block.ok.part holds20_9 0 3339 (by decide +kernel)))

theorem holds19_5 : Block.ok 22 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_6 3795 99) (Block.add data20_7 (Block.part data20_8 0 1795)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3795 99 (by decide +kernel)) (Block.ok.add holds20_7 (Block.ok.part holds20_8 0 1795 (by decide +kernel))))

theorem holds19_4 : Block.ok 22 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_5 2270 1624) (Block.part data20_6 0 3795))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2270 1624 (by decide +kernel)) (Block.ok.part holds20_6 0 3795 (by decide +kernel)))

theorem holds19_3 : Block.ok 22 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_4 560 3334) (Block.part data20_5 0 2270))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 560 3334 (by decide +kernel)) (Block.ok.part holds20_5 0 2270 (by decide +kernel)))

theorem holds19_2 : Block.ok 22 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 2982 912) (Block.add data20_3 (Block.part data20_4 0 560)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2982 912 (by decide +kernel)) (Block.ok.add holds20_3 (Block.ok.part holds20_4 0 560 (by decide +kernel))))

theorem holds19_1 : Block.ok 22 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 1543 2351) (Block.part data20_2 0 2982))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1543 2351 (by decide +kernel)) (Block.ok.part holds20_2 0 2982 (by decide +kernel)))

theorem holds19_0 : Block.ok 22 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 1543))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 1543 (by decide +kernel)))

theorem holds18_7 : Block.ok 22 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_11 1418 2381) data19_12)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1418 2381 (by decide +kernel)) holds19_12)

theorem holds18_6 : Block.ok 22 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_9 2790 1009) (Block.add data19_10 (Block.part data19_11 0 1418)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2790 1009 (by decide +kernel)) (Block.ok.add holds19_10 (Block.ok.part holds19_11 0 1418 (by decide +kernel))))

theorem holds18_5 : Block.ok 22 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_8 386 3413) (Block.part data19_9 0 2790))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 386 3413 (by decide +kernel)) (Block.ok.part holds19_9 0 2790 (by decide +kernel)))

theorem holds18_4 : Block.ok 22 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_6 1946 1853) (Block.add data19_7 (Block.part data19_8 0 386)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1946 1853 (by decide +kernel)) (Block.ok.add holds19_7 (Block.ok.part holds19_8 0 386 (by decide +kernel))))

theorem holds18_3 : Block.ok 22 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_4 3418 381) (Block.add data19_5 (Block.part data19_6 0 1946)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3418 381 (by decide +kernel)) (Block.ok.add holds19_5 (Block.ok.part holds19_6 0 1946 (by decide +kernel))))

theorem holds18_2 : Block.ok 22 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_3 1039 2760) (Block.part data19_4 0 3418))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1039 2760 (by decide +kernel)) (Block.ok.part holds19_4 0 3418 (by decide +kernel)))

theorem holds18_1 : Block.ok 22 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 2321 1478) (Block.add data19_2 (Block.part data19_3 0 1039)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2321 1478 (by decide +kernel)) (Block.ok.add holds19_2 (Block.ok.part holds19_3 0 1039 (by decide +kernel))))

theorem holds18_0 : Block.ok 22 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 2321))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 2321 (by decide +kernel)))

theorem holds17_4 : Block.ok 22 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_6 1718 2133) data18_7)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1718 2133 (by decide +kernel)) holds18_7)

theorem holds17_3 : Block.ok 22 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_4 3283 568) (Block.add data18_5 (Block.part data18_6 0 1718)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3283 568 (by decide +kernel)) (Block.ok.add holds18_5 (Block.ok.part holds18_6 0 1718 (by decide +kernel))))

theorem holds17_2 : Block.ok 22 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_3 924 2927) (Block.part data18_4 0 3283))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 924 2927 (by decide +kernel)) (Block.ok.part holds18_4 0 3283 (by decide +kernel)))

theorem holds17_1 : Block.ok 22 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 2371 1480) (Block.add data18_2 (Block.part data18_3 0 924)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2371 1480 (by decide +kernel)) (Block.ok.add holds18_2 (Block.ok.part holds18_3 0 924 (by decide +kernel))))

theorem holds17_0 : Block.ok 22 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 2371))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 2371 (by decide +kernel)))

theorem holds16_2 : Block.ok 22 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_3 1220 2382) data17_4)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 1220 2382 (by decide +kernel)) holds17_4)

theorem holds16_1 : Block.ok 22 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 2379 1223) (Block.add data17_2 (Block.part data17_3 0 1220)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 2379 1223 (by decide +kernel)) (Block.ok.add holds17_2 (Block.ok.part holds17_3 0 1220 (by decide +kernel))))

theorem holds16_0 : Block.ok 22 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 2379))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 2379 (by decide +kernel)))

theorem holds15_1 : Block.ok 22 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1958 1462) data16_2)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1958 1462 (by decide +kernel)) holds16_2)

theorem holds15_0 : Block.ok 22 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1958))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1958 (by decide +kernel)))

theorem holds14_1 : Block.ok 22 data14_1 :=
  Block.pass (b := (Block.part data15_1 150 3349)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 150 3349 (by decide +kernel))

theorem holds14_0 : Block.ok 22 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 150))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 150 (by decide +kernel)))

theorem holds13_0 : Block.ok 22 data13_0 :=
  Block.pass (b := (Block.add data14_0 data14_1)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 holds14_1)

theorem holds12_0 : Block.ok 22 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 22 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 22 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 22 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 22 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 22 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 22 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 22 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 22 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 22 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 22 data2_0 :=
  Block.pass (b := data3_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 22 data1_0 :=
  Block.pass (b := data2_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 22 data0_0 :=
  Block.pass (b := data1_0) (pressureRule 22 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 22 250) :
    verifyTree (termNode 22) 144 (termRoot 22) = true :=
  Block.from_root (v := data0_0) (pressureRule 22 domain) domain
    (by decide +kernel) holds0_0 h
