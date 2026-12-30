module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S012.Data

/-! Terminal root 16. The kernel checks every transition on 163,198 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := data23_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds23_0

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_0 789 1063)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 789 1063 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.part data22_0 283 506)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 283 506 (by decide +kernel))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 283)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 283 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_2 1370 1933)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 1370 1933 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 2496 806) (Block.part data21_2 0 1370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2496 806 (by decide +kernel)) (Block.ok.part holds21_2 0 1370 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.part data21_1 113 2383)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 113 2383 (by decide +kernel))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 1441 1861) (Block.part data21_1 0 113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 1441 1861 (by decide +kernel)) (Block.ok.part holds21_1 0 113 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 1441)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 1441 (by decide +kernel))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.part data20_4 1329 2662)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 1329 2662 (by decide +kernel))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 2526 1464) (Block.part data20_4 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2526 1464 (by decide +kernel)) (Block.ok.part holds20_4 0 1329 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 3571 419) (Block.part data20_3 0 2526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3571 419 (by decide +kernel)) (Block.ok.part holds20_3 0 2526 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.part data20_2 326 3245)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 326 3245 (by decide +kernel))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1272 2718) (Block.part data20_2 0 326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1272 2718 (by decide +kernel)) (Block.ok.part holds20_2 0 326 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2342 1648) (Block.part data20_1 0 1272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2342 1648 (by decide +kernel)) (Block.ok.part holds20_1 0 1272 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2342)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2342 (by decide +kernel))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.part data19_6 253 3695)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_6 253 3695 (by decide +kernel))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 354 3594) (Block.part data19_6 0 253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 354 3594 (by decide +kernel)) (Block.ok.part holds19_6 0 253 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 816 3132) (Block.part data19_5 0 354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 816 3132 (by decide +kernel)) (Block.ok.part holds19_5 0 354 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 1071 2877) (Block.part data19_4 0 816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1071 2877 (by decide +kernel)) (Block.ok.part holds19_4 0 816 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 1517 2431) (Block.part data19_3 0 1071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1517 2431 (by decide +kernel)) (Block.ok.part holds19_3 0 1071 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 2218 1730) (Block.part data19_2 0 1517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2218 1730 (by decide +kernel)) (Block.ok.part holds19_2 0 1517 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2926 1022) (Block.part data19_1 0 2218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2926 1022 (by decide +kernel)) (Block.ok.part holds19_1 0 2218 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2926)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2926 (by decide +kernel))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.part data18_7 138 3885)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_7 138 3885 (by decide +kernel))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 264 3758) (Block.part data18_7 0 138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 264 3758 (by decide +kernel)) (Block.ok.part holds18_7 0 138 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 484 3538) (Block.part data18_6 0 264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 484 3538 (by decide +kernel)) (Block.ok.part holds18_6 0 264 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 626 3396) (Block.part data18_5 0 484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 626 3396 (by decide +kernel)) (Block.ok.part holds18_5 0 484 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 914 3108) (Block.part data18_4 0 626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 914 3108 (by decide +kernel)) (Block.ok.part holds18_4 0 626 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 1271 2751) (Block.part data18_3 0 914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1271 2751 (by decide +kernel)) (Block.ok.part holds18_3 0 914 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 1944 2078) (Block.part data18_2 0 1271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1944 2078 (by decide +kernel)) (Block.ok.part holds18_2 0 1271 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2931 1091) (Block.part data18_1 0 1944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2931 1091 (by decide +kernel)) (Block.ok.part holds18_1 0 1944 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.part data18_0 0 2931)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_0 0 2931 (by decide +kernel))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 3901 30) data17_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3901 30 (by decide +kernel)) holds17_8)

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 3838 93) (Block.part data17_7 0 3901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 3838 93 (by decide +kernel)) (Block.ok.part holds17_7 0 3901 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 3764 167) (Block.part data17_6 0 3838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3764 167 (by decide +kernel)) (Block.ok.part holds17_6 0 3838 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 3715 217) (Block.part data17_5 0 3764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3715 217 (by decide +kernel)) (Block.ok.part holds17_5 0 3764 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 3624 307) (Block.part data17_4 0 3715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3624 307 (by decide +kernel)) (Block.ok.part holds17_4 0 3715 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 3586 345) (Block.part data17_3 0 3624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3586 345 (by decide +kernel)) (Block.ok.part holds17_3 0 3624 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3658 273) (Block.part data17_2 0 3586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3658 273 (by decide +kernel)) (Block.ok.part holds17_2 0 3586 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3841 90) (Block.part data17_1 0 3658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3841 90 (by decide +kernel)) (Block.ok.part holds17_1 0 3658 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3841)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3841 (by decide +kernel))
