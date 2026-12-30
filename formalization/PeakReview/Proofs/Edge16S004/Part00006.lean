module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S004.Data

/-! Terminal root 16. The kernel checks every transition on 161,451 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := data30_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds30_0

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

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.part data26_0 1563 1932)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 1563 1932 (by decide +kernel))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 1563)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 1563 (by decide +kernel))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 1969 428) data25_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 1969 428 (by decide +kernel)) holds25_1)

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 1969)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 1969 (by decide +kernel))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2559 277) data24_1)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2559 277 (by decide +kernel)) holds24_1)

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2559)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2559 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.part data23_1 881 2399)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_1 881 2399 (by decide +kernel))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 1998 1282) (Block.part data23_1 0 881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 1998 1282 (by decide +kernel)) (Block.ok.part holds23_1 0 881 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 1998)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 1998 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2452 331) data22_2)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2452 331 (by decide +kernel)) holds22_2)

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2445 338) (Block.part data22_1 0 2452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2445 338 (by decide +kernel)) (Block.ok.part holds22_1 0 2452 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2445)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2445 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_2 1896 2097)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_2 1896 2097 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3422 570) (Block.part data21_2 0 1896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3422 570 (by decide +kernel)) (Block.ok.part holds21_2 0 1896 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.part data21_1 1146 2276)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 1146 2276 (by decide +kernel))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2460 1532) (Block.part data21_1 0 1146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2460 1532 (by decide +kernel)) (Block.ok.part holds21_1 0 1146 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2460)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2460 (by decide +kernel))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.part data20_4 1442 2491)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 1442 2491 (by decide +kernel))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_3 2989 944) (Block.part data20_4 0 1442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2989 944 (by decide +kernel)) (Block.ok.part holds20_4 0 1442 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.part data20_3 680 2309)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 680 2309 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 2081 1852) (Block.part data20_3 0 680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2081 1852 (by decide +kernel)) (Block.ok.part holds20_3 0 680 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 3430 503) (Block.part data20_2 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3430 503 (by decide +kernel)) (Block.ok.part holds20_2 0 2081 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.part data20_1 859 2571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 859 2571 (by decide +kernel))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2178 1755) (Block.part data20_1 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2178 1755 (by decide +kernel)) (Block.ok.part holds20_1 0 859 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2178)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2178 (by decide +kernel))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 3371 292) data19_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3371 292 (by decide +kernel)) holds19_7)

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 3251 412) (Block.part data19_6 0 3371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3251 412 (by decide +kernel)) (Block.ok.part holds19_6 0 3371 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 3336 327) (Block.part data19_5 0 3251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3336 327 (by decide +kernel)) (Block.ok.part holds19_5 0 3251 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 3467 196) (Block.part data19_4 0 3336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3467 196 (by decide +kernel)) (Block.ok.part holds19_4 0 3336 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.part data19_3 180 3287)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_3 180 3287 (by decide +kernel))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 688 2975) (Block.part data19_3 0 180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 688 2975 (by decide +kernel)) (Block.ok.part holds19_3 0 180 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 1204 2459) (Block.part data19_2 0 688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1204 2459 (by decide +kernel)) (Block.ok.part holds19_2 0 688 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2085 1578) (Block.part data19_1 0 1204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2085 1578 (by decide +kernel)) (Block.ok.part holds19_1 0 1204 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2085)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2085 (by decide +kernel))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_7 3932 62) data18_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3932 62 (by decide +kernel)) holds18_8)

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.part data18_7 66 3866)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_7 66 3866 (by decide +kernel))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_6 422 3572) (Block.part data18_7 0 66))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 422 3572 (by decide +kernel)) (Block.ok.part holds18_7 0 66 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_5 627 3367) (Block.part data18_6 0 422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 627 3367 (by decide +kernel)) (Block.ok.part holds18_6 0 422 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_4 931 3064) (Block.part data18_5 0 627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 931 3064 (by decide +kernel)) (Block.ok.part holds18_5 0 627 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_3 1292 2702) (Block.part data18_4 0 931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1292 2702 (by decide +kernel)) (Block.ok.part holds18_4 0 931 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_2 1658 2336) (Block.part data18_3 0 1292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1658 2336 (by decide +kernel)) (Block.ok.part holds18_3 0 1292 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_1 2036 1958) (Block.part data18_2 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 2036 1958 (by decide +kernel)) (Block.ok.part holds18_2 0 1658 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_0 2869 1125) (Block.part data18_1 0 2036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_0 2869 1125 (by decide +kernel)) (Block.ok.part holds18_1 0 2036 (by decide +kernel)))
