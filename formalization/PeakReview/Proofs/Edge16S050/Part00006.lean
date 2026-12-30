module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S050.Data

/-! Terminal root 16. The kernel checks every transition on 162,537 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S050
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := data29_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds29_0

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

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.part data24_0 2170 1018)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 2170 1018 (by decide +kernel))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2170)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2170 (by decide +kernel))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.part data23_1 220 1978)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 220 1978 (by decide +kernel))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.add data23_0 (Block.part data23_1 0 220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds23_0 (Block.ok.part holds23_1 0 220 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.part data22_1 2075 1941)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 2075 1941 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 243 1832)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 243 1832 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2131 1884) (Block.part data22_1 0 243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2131 1884 (by decide +kernel)) (Block.ok.part holds22_1 0 243 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2131)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2131 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.part data21_3 2113 1846)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 2113 1846 (by decide +kernel))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.part data21_3 104 2009)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 104 2009 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 1940 2019) (Block.part data21_3 0 104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1940 2019 (by decide +kernel)) (Block.ok.part holds21_3 0 104 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3684 275) (Block.part data21_2 0 1940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3684 275 (by decide +kernel)) (Block.ok.part holds21_2 0 1940 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.part data21_1 1285 2399)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 1285 2399 (by decide +kernel))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2664 1294) (Block.part data21_1 0 1285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2664 1294 (by decide +kernel)) (Block.ok.part holds21_1 0 1285 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2664)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2664 (by decide +kernel))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.part data20_6 1428 2328)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_6 1428 2328 (by decide +kernel))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 2694 1062) (Block.part data20_6 0 1428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2694 1062 (by decide +kernel)) (Block.ok.part holds20_6 0 1428 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 3581 174) (Block.part data20_5 0 2694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3581 174 (by decide +kernel)) (Block.ok.part holds20_5 0 2694 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.part data20_4 820 2761)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 820 2761 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 1575 2181) (Block.part data20_4 0 820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1575 2181 (by decide +kernel)) (Block.ok.part holds20_4 0 820 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2321 1434) (Block.part data20_3 0 1575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2321 1434 (by decide +kernel)) (Block.ok.part holds20_3 0 1575 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3029 727) (Block.part data20_2 0 2321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3029 727 (by decide +kernel)) (Block.ok.part holds20_2 0 2321 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3423 332) (Block.part data20_1 0 3029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3423 332 (by decide +kernel)) (Block.ok.part holds20_1 0 3029 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3423)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3423 (by decide +kernel))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.part data19_8 752 3261)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_8 752 3261 (by decide +kernel))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_7 1836 2177) (Block.part data19_8 0 752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1836 2177 (by decide +kernel)) (Block.ok.part holds19_8 0 752 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 2765 1247) (Block.part data19_7 0 1836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2765 1247 (by decide +kernel)) (Block.ok.part holds19_7 0 1836 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 3659 354) (Block.part data19_6 0 2765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3659 354 (by decide +kernel)) (Block.ok.part holds19_6 0 2765 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.part data19_5 551 3108)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_5 551 3108 (by decide +kernel))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 1396 2616) (Block.part data19_5 0 551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1396 2616 (by decide +kernel)) (Block.ok.part holds19_5 0 551 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 2166 1847) (Block.part data19_4 0 1396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2166 1847 (by decide +kernel)) (Block.ok.part holds19_4 0 1396 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 2767 1245) (Block.part data19_3 0 2166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 2767 1245 (by decide +kernel)) (Block.ok.part holds19_3 0 2166 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 3354 659) (Block.part data19_2 0 2767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 3354 659 (by decide +kernel)) (Block.ok.part holds19_2 0 2767 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3761 251) (Block.part data19_1 0 3354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3761 251 (by decide +kernel)) (Block.ok.part holds19_1 0 3354 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3761)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3761 (by decide +kernel))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.part data18_10 191 3697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_10 191 3697 (by decide +kernel))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 414 3474) (Block.part data18_10 0 191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 414 3474 (by decide +kernel)) (Block.ok.part holds18_10 0 191 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 503 3384) (Block.part data18_9 0 414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 503 3384 (by decide +kernel)) (Block.ok.part holds18_9 0 414 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 553 3335) (Block.part data18_8 0 503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 553 3335 (by decide +kernel)) (Block.ok.part holds18_8 0 503 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 594 3294) (Block.part data18_7 0 553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 594 3294 (by decide +kernel)) (Block.ok.part holds18_7 0 553 (by decide +kernel)))
