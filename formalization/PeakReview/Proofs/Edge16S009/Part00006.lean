module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S009.Data

/-! Terminal root 16. The kernel checks every transition on 156,206 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := data28_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds28_0

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := data27_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := data26_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds26_0

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := data25_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds25_0

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := data24_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds24_0

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.part data23_0 1403 1288)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 1403 1288 (by decide +kernel))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1403)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1403 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.part data22_1 204 2053)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 204 2053 (by decide +kernel))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.add data22_0 (Block.part data22_1 0 204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds22_0 (Block.ok.part holds22_1 0 204 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.part data21_1 2174 1775)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 2174 1775 (by decide +kernel))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.part data21_1 220 1954)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 220 1954 (by decide +kernel))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2302 1646) (Block.part data21_1 0 220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2302 1646 (by decide +kernel)) (Block.ok.part holds21_1 0 220 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2302)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2302 (by decide +kernel))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.part data20_3 1365 2340)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 1365 2340 (by decide +kernel))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_2 2752 952) (Block.part data20_3 0 1365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2752 952 (by decide +kernel)) (Block.ok.part holds20_3 0 1365 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.part data20_2 535 2217)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 535 2217 (by decide +kernel))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 2331 1374) (Block.part data20_2 0 535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2331 1374 (by decide +kernel)) (Block.ok.part holds20_2 0 535 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.part data20_1 412 1919)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 412 1919 (by decide +kernel))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2124 1580) (Block.part data20_1 0 412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2124 1580 (by decide +kernel)) (Block.ok.part holds20_1 0 412 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2124)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2124 (by decide +kernel))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 3342 180) data19_6)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3342 180 (by decide +kernel)) holds19_6)

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.part data19_5 26 3316)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_5 26 3316 (by decide +kernel))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 369 3153) (Block.part data19_5 0 26))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 369 3153 (by decide +kernel)) (Block.ok.part holds19_5 0 26 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 832 2689) (Block.part data19_4 0 369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 832 2689 (by decide +kernel)) (Block.ok.part holds19_4 0 369 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 1441 2081) (Block.part data19_3 0 832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1441 2081 (by decide +kernel)) (Block.ok.part holds19_3 0 832 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 2135 1387) (Block.part data19_2 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2135 1387 (by decide +kernel)) (Block.ok.part holds19_2 0 1441 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2721 800) (Block.part data19_1 0 2135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2721 800 (by decide +kernel)) (Block.ok.part holds19_1 0 2135 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2721)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2721 (by decide +kernel))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_6 3978 5) data18_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3978 5 (by decide +kernel)) holds18_7)

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.part data18_6 202 3776)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_6 202 3776 (by decide +kernel))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 589 3394) (Block.part data18_6 0 202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 589 3394 (by decide +kernel)) (Block.ok.part holds18_6 0 202 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 870 3112) (Block.part data18_5 0 589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 870 3112 (by decide +kernel)) (Block.ok.part holds18_5 0 589 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 1251 2732) (Block.part data18_4 0 870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1251 2732 (by decide +kernel)) (Block.ok.part holds18_4 0 870 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 1840 2143) (Block.part data18_3 0 1251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1840 2143 (by decide +kernel)) (Block.ok.part holds18_3 0 1251 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2425 1558) (Block.part data18_2 0 1840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2425 1558 (by decide +kernel)) (Block.ok.part holds18_2 0 1840 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 3061 921) (Block.part data18_1 0 2425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 3061 921 (by decide +kernel)) (Block.ok.part holds18_1 0 2425 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 3061)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 3061 (by decide +kernel))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 3172 479) data17_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3172 479 (by decide +kernel)) holds17_8)

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 2934 717) (Block.part data17_7 0 3172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2934 717 (by decide +kernel)) (Block.ok.part holds17_7 0 3172 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 2833 819) (Block.part data17_6 0 2934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2833 819 (by decide +kernel)) (Block.ok.part holds17_6 0 2934 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 2780 871) (Block.part data17_5 0 2833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2780 871 (by decide +kernel)) (Block.ok.part holds17_5 0 2833 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 2725 926) (Block.part data17_4 0 2780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2725 926 (by decide +kernel)) (Block.ok.part holds17_4 0 2780 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 2788 864) (Block.part data17_3 0 2725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2788 864 (by decide +kernel)) (Block.ok.part holds17_3 0 2725 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 2970 681) (Block.part data17_2 0 2788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 2970 681 (by decide +kernel)) (Block.ok.part holds17_2 0 2788 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3226 425) (Block.part data17_1 0 2970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3226 425 (by decide +kernel)) (Block.ok.part holds17_1 0 2970 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3226)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3226 (by decide +kernel))
