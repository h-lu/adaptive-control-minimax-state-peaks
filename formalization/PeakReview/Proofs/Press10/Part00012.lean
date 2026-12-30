module

public import PeakReview.Proofs.Press10.Part00006

/-! Terminal root 10. The kernel checks every transition on 113,859 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press10
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_1 : Block.ok 10 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 112 3199) (Block.part data24_2 0 108))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 112 3199 (by decide +kernel)) (Block.ok.part holds24_2 0 108 (by decide +kernel)))

theorem holds23_0 : Block.ok 10 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 112))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 112 (by decide +kernel)))

theorem holds22_3 : Block.ok 10 data22_3 :=
  Block.pass (b := (Block.part data23_2 867 2890)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 867 2890 (by decide +kernel))

theorem holds22_2 : Block.ok 10 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1785 1972) (Block.part data23_2 0 867))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1785 1972 (by decide +kernel)) (Block.ok.part holds23_2 0 867 (by decide +kernel)))

theorem holds22_1 : Block.ok 10 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2710 1046) (Block.part data23_1 0 1785))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2710 1046 (by decide +kernel)) (Block.ok.part holds23_1 0 1785 (by decide +kernel)))

theorem holds22_0 : Block.ok 10 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2710)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2710 (by decide +kernel))

theorem holds21_4 : Block.ok 10 data21_4 :=
  Block.pass (b := (Block.part data22_3 718 2912)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 718 2912 (by decide +kernel))

theorem holds21_3 : Block.ok 10 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 1470 2160) (Block.part data22_3 0 718))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1470 2160 (by decide +kernel)) (Block.ok.part holds22_3 0 718 (by decide +kernel)))

theorem holds21_2 : Block.ok 10 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2213 1417) (Block.part data22_2 0 1470))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2213 1417 (by decide +kernel)) (Block.ok.part holds22_2 0 1470 (by decide +kernel)))

theorem holds21_1 : Block.ok 10 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2918 712) (Block.part data22_1 0 2213))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2918 712 (by decide +kernel)) (Block.ok.part holds22_1 0 2213 (by decide +kernel)))

theorem holds21_0 : Block.ok 10 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2918)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2918 (by decide +kernel))

theorem holds20_4 : Block.ok 10 data20_4 :=
  Block.pass (b := (Block.part data21_4 302 3481)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 302 3481 (by decide +kernel))

theorem holds20_3 : Block.ok 10 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 364 3419) (Block.part data21_4 0 302))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 364 3419 (by decide +kernel)) (Block.ok.part holds21_4 0 302 (by decide +kernel)))

theorem holds20_2 : Block.ok 10 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 374 3409) (Block.part data21_3 0 364))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 374 3409 (by decide +kernel)) (Block.ok.part holds21_3 0 364 (by decide +kernel)))

theorem holds20_1 : Block.ok 10 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 310 3473) (Block.part data21_2 0 374))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 310 3473 (by decide +kernel)) (Block.ok.part holds21_2 0 374 (by decide +kernel)))

theorem holds20_0 : Block.ok 10 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 310))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 310 (by decide +kernel)))

theorem holds19_3 : Block.ok 10 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 2895 989) data20_4)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2895 989 (by decide +kernel)) holds20_4)

theorem holds19_2 : Block.ok 10 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 1907 1977) (Block.part data20_3 0 2895))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1907 1977 (by decide +kernel)) (Block.ok.part holds20_3 0 2895 (by decide +kernel)))

theorem holds19_1 : Block.ok 10 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 921 2963) (Block.part data20_2 0 1907))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 921 2963 (by decide +kernel)) (Block.ok.part holds20_2 0 1907 (by decide +kernel)))

theorem holds19_0 : Block.ok 10 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 921))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 921 (by decide +kernel)))

theorem holds18_2 : Block.ok 10 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 2601 1032) data19_3)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2601 1032 (by decide +kernel)) holds19_3)

theorem holds18_1 : Block.ok 10 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 1316 2317) (Block.part data19_2 0 2601))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1316 2317 (by decide +kernel)) (Block.ok.part holds19_2 0 2601 (by decide +kernel)))

theorem holds18_0 : Block.ok 10 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 1316))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 1316 (by decide +kernel)))

theorem holds17_1 : Block.ok 10 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1761 1632) data18_2)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1761 1632 (by decide +kernel)) holds18_2)

theorem holds17_0 : Block.ok 10 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1761))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1761 (by decide +kernel)))

theorem holds16_1 : Block.ok 10 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3307 1) data17_1)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3307 1 (by decide +kernel)) holds17_1)

theorem holds16_0 : Block.ok 10 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3307)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3307 (by decide +kernel))

theorem holds15_1 : Block.ok 10 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_0 2253 59) data16_1)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_0 2253 59 (by decide +kernel)) holds16_1)

theorem holds15_0 : Block.ok 10 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 2253)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 2253 (by decide +kernel))

theorem holds14_1 : Block.ok 10 data14_1 :=
  Block.pass (b := (Block.part data15_1 314 2516)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.part holds15_1 314 2516 (by decide +kernel))

theorem holds14_0 : Block.ok 10 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 314))) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 314 (by decide +kernel)))

theorem holds13_0 : Block.ok 10 data13_0 :=
  Block.pass (b := (Block.add data14_0 data14_1)) (pressureRule 10 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 holds14_1)

theorem holds12_0 : Block.ok 10 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 10 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 10 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 10 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 10 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 10 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 10 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 10 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_0 : Block.ok 10 data4_0 :=
  Block.pass (b := data5_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds5_0

theorem holds3_0 : Block.ok 10 data3_0 :=
  Block.pass (b := data4_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds4_0

theorem holds2_0 : Block.ok 10 data2_0 :=
  Block.pass (b := data3_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds3_0

theorem holds1_0 : Block.ok 10 data1_0 :=
  Block.pass (b := data2_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds2_0

theorem holds0_0 : Block.ok 10 data0_0 :=
  Block.pass (b := data1_0) (pressureRule 10 domain) domain
    (by decide +kernel)
    holds1_0

theorem from_clear (h : Mesh.Depth.clear 10 250) :
    verifyTree (termNode 10) 144 (termRoot 10) = true :=
  Block.from_root (v := data0_0) (pressureRule 10 domain) domain
    (by decide +kernel) holds0_0 h
