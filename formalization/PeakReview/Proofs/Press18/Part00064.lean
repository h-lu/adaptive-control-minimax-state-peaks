module

public import PeakReview.Proofs.Press18.Part00058

/-! Terminal root 18. The kernel checks every transition on 110,771 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press18
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_9 : Block.ok 18 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_12 2528 1365) data20_13)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2528 1365 (by decide +kernel)) holds20_13)

theorem holds19_8 : Block.ok 18 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_11 1032 2861) (Block.part data20_12 0 2528))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1032 2861 (by decide +kernel)) (Block.ok.part holds20_12 0 2528 (by decide +kernel)))

theorem holds19_7 : Block.ok 18 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_9 3311 581) (Block.add data20_10 (Block.part data20_11 0 1032)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3311 581 (by decide +kernel)) (Block.ok.add holds20_10 (Block.ok.part holds20_11 0 1032 (by decide +kernel))))

theorem holds19_6 : Block.ok 18 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_8 1927 1966) (Block.part data20_9 0 3311))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1927 1966 (by decide +kernel)) (Block.ok.part holds20_9 0 3311 (by decide +kernel)))

theorem holds19_5 : Block.ok 18 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_7 401 3492) (Block.part data20_8 0 1927))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 401 3492 (by decide +kernel)) (Block.ok.part holds20_8 0 1927 (by decide +kernel)))

theorem holds19_4 : Block.ok 18 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_5 2725 1168) (Block.add data20_6 (Block.part data20_7 0 401)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2725 1168 (by decide +kernel)) (Block.ok.add holds20_6 (Block.ok.part holds20_7 0 401 (by decide +kernel))))

theorem holds19_3 : Block.ok 18 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_4 1110 2782) (Block.part data20_5 0 2725))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1110 2782 (by decide +kernel)) (Block.ok.part holds20_5 0 2725 (by decide +kernel)))

theorem holds19_2 : Block.ok 18 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 3312 581) (Block.add data20_3 (Block.part data20_4 0 1110)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3312 581 (by decide +kernel)) (Block.ok.add holds20_3 (Block.ok.part holds20_4 0 1110 (by decide +kernel))))

theorem holds19_1 : Block.ok 18 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 1754 2139) (Block.part data20_2 0 3312))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1754 2139 (by decide +kernel)) (Block.ok.part holds20_2 0 3312 (by decide +kernel)))

theorem holds19_0 : Block.ok 18 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 1754))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 1754 (by decide +kernel)))

theorem holds18_6 : Block.ok 18 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_8 2607 1308) data19_9)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2607 1308 (by decide +kernel)) holds19_9)

theorem holds18_5 : Block.ok 18 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_7 831 3084) (Block.part data19_8 0 2607))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 831 3084 (by decide +kernel)) (Block.ok.part holds19_8 0 2607 (by decide +kernel)))

theorem holds18_4 : Block.ok 18 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_5 2977 937) (Block.add data19_6 (Block.part data19_7 0 831)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2977 937 (by decide +kernel)) (Block.ok.add holds19_6 (Block.ok.part holds19_7 0 831 (by decide +kernel))))

theorem holds18_3 : Block.ok 18 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_4 1498 2417) (Block.part data19_5 0 2977))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1498 2417 (by decide +kernel)) (Block.ok.part holds19_5 0 2977 (by decide +kernel)))

theorem holds18_2 : Block.ok 18 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 3750 165) (Block.add data19_3 (Block.part data19_4 0 1498)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3750 165 (by decide +kernel)) (Block.ok.add holds19_3 (Block.ok.part holds19_4 0 1498 (by decide +kernel))))

theorem holds18_1 : Block.ok 18 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 1760 2155) (Block.part data19_2 0 3750))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1760 2155 (by decide +kernel)) (Block.ok.part holds19_2 0 3750 (by decide +kernel)))

theorem holds18_0 : Block.ok 18 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 1760))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 1760 (by decide +kernel)))

theorem holds17_3 : Block.ok 18 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_5 1189 2506) data18_6)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 1189 2506 (by decide +kernel)) holds18_6)

theorem holds17_2 : Block.ok 18 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_3 2111 1585) (Block.add data18_4 (Block.part data18_5 0 1189)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2111 1585 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 1189 (by decide +kernel))))

theorem holds17_1 : Block.ok 18 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 2964 731) (Block.add data18_2 (Block.part data18_3 0 2111)))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2964 731 (by decide +kernel)) (Block.ok.add holds18_2 (Block.ok.part holds18_3 0 2111 (by decide +kernel))))

theorem holds17_0 : Block.ok 18 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 2964))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 2964 (by decide +kernel)))

theorem holds16_2 : Block.ok 18 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2875 1107) data17_3)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2875 1107 (by decide +kernel)) holds17_3)

theorem holds16_1 : Block.ok 18 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1660 2323) (Block.part data17_2 0 2875))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1660 2323 (by decide +kernel)) (Block.ok.part holds17_2 0 2875 (by decide +kernel)))

theorem holds16_0 : Block.ok 18 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1660))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1660 (by decide +kernel)))

theorem holds15_1 : Block.ok 18 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1887 1381) data16_2)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1887 1381 (by decide +kernel)) holds16_2)

theorem holds15_0 : Block.ok 18 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1887))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1887 (by decide +kernel)))

theorem holds14_1 : Block.ok 18 data14_1 :=
  Block.pass (b := (Block.part data15_1 219 3412)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 219 3412 (by decide +kernel))

theorem holds14_0 : Block.ok 18 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 219))) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 219 (by decide +kernel)))

theorem holds13_0 : Block.ok 18 data13_0 :=
  Block.pass (b := (Block.add data14_0 data14_1)) (pressureRule 18 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 holds14_1)

theorem holds12_0 : Block.ok 18 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 18 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 18 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 18 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 18 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 18 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 18 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 18 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 18 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 18 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 18 data2_0 :=
  Block.pass (b := data3_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 18 data1_0 :=
  Block.pass (b := data2_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 18 data0_0 :=
  Block.pass (b := data1_0) (pressureRule 18 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 18 250) :
    verifyTree (termNode 18) 144 (termRoot 18) = true :=
  Block.from_root (v := data0_0) (pressureRule 18 domain) domain
    (by decide +kernel) holds0_0 h
