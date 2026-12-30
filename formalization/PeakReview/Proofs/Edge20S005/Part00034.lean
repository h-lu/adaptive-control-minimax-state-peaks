module

public import PeakReview.Proofs.Edge20S005.Part00027

/-! Terminal root 20. The kernel checks every transition on 164,223 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_12 2505 1462) (Block.part data17_13 0 2450))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 2505 1462 (by decide +kernel)) (Block.ok.part holds17_13 0 2450 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_11 2587 1379) (Block.part data17_12 0 2505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2587 1379 (by decide +kernel)) (Block.ok.part holds17_12 0 2505 (by decide +kernel)))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_10 2614 1352) (Block.part data17_11 0 2587))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2614 1352 (by decide +kernel)) (Block.ok.part holds17_11 0 2587 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_9 2474 1493) (Block.part data17_10 0 2614))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 2474 1493 (by decide +kernel)) (Block.ok.part holds17_10 0 2614 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_8 2373 1593) (Block.part data17_9 0 2474))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2373 1593 (by decide +kernel)) (Block.ok.part holds17_9 0 2474 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_7 2268 1698) (Block.part data17_8 0 2373))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2268 1698 (by decide +kernel)) (Block.ok.part holds17_8 0 2373 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_6 2364 1603) (Block.part data17_7 0 2268))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2364 1603 (by decide +kernel)) (Block.ok.part holds17_7 0 2268 (by decide +kernel)))

theorem holds16_6 : Block.ok 20 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 2493 1473) (Block.part data17_6 0 2364))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 2493 1473 (by decide +kernel)) (Block.ok.part holds17_6 0 2364 (by decide +kernel)))

theorem holds16_5 : Block.ok 20 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 2666 1300) (Block.part data17_5 0 2493))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2666 1300 (by decide +kernel)) (Block.ok.part holds17_5 0 2493 (by decide +kernel)))

theorem holds16_4 : Block.ok 20 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 2733 1234) (Block.part data17_4 0 2666))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2733 1234 (by decide +kernel)) (Block.ok.part holds17_4 0 2666 (by decide +kernel)))

theorem holds16_3 : Block.ok 20 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 2863 1103) (Block.part data17_3 0 2733))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2863 1103 (by decide +kernel)) (Block.ok.part holds17_3 0 2733 (by decide +kernel)))

theorem holds16_2 : Block.ok 20 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3229 737) (Block.part data17_2 0 2863))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3229 737 (by decide +kernel)) (Block.ok.part holds17_2 0 2863 (by decide +kernel)))

theorem holds16_1 : Block.ok 20 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3522 444) (Block.part data17_1 0 3229))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3522 444 (by decide +kernel)) (Block.ok.part holds17_1 0 3229 (by decide +kernel)))

theorem holds16_0 : Block.ok 20 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3522)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3522 (by decide +kernel))

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_27 3089 831) data16_28)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 3089 831 (by decide +kernel)) holds16_28)

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_26 2447 1473) (Block.part data16_27 0 3089))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 2447 1473 (by decide +kernel)) (Block.ok.part holds16_27 0 3089 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_25 1842 2077) (Block.part data16_26 0 2447))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 1842 2077 (by decide +kernel)) (Block.ok.part holds16_26 0 2447 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_24 1179 2741) (Block.part data16_25 0 1842))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 1179 2741 (by decide +kernel)) (Block.ok.part holds16_25 0 1842 (by decide +kernel)))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_23 543 3377) (Block.part data16_24 0 1179))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 543 3377 (by decide +kernel)) (Block.ok.part holds16_24 0 1179 (by decide +kernel)))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_22 186 3733) (Block.part data16_23 0 543))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 186 3733 (by decide +kernel)) (Block.ok.part holds16_23 0 543 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_20 3776 144) (Block.add data16_21 (Block.part data16_22 0 186)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 3776 144 (by decide +kernel)) (Block.ok.add holds16_21 (Block.ok.part holds16_22 0 186 (by decide +kernel))))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_19 3611 308) (Block.part data16_20 0 3776))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 3611 308 (by decide +kernel)) (Block.ok.part holds16_20 0 3776 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_18 3505 415) (Block.part data16_19 0 3611))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 3505 415 (by decide +kernel)) (Block.ok.part holds16_19 0 3611 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_17 3344 576) (Block.part data16_18 0 3505))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 3344 576 (by decide +kernel)) (Block.ok.part holds16_18 0 3505 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_16 3062 857) (Block.part data16_17 0 3344))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 3062 857 (by decide +kernel)) (Block.ok.part holds16_17 0 3344 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_15 2768 1152) (Block.part data16_16 0 3062))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 2768 1152 (by decide +kernel)) (Block.ok.part holds16_16 0 3062 (by decide +kernel)))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_14 2448 1472) (Block.part data16_15 0 2768))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2448 1472 (by decide +kernel)) (Block.ok.part holds16_15 0 2768 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_13 2278 1642) (Block.part data16_14 0 2448))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2278 1642 (by decide +kernel)) (Block.ok.part holds16_14 0 2448 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_12 2055 1864) (Block.part data16_13 0 2278))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2055 1864 (by decide +kernel)) (Block.ok.part holds16_13 0 2278 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_11 1749 2171) (Block.part data16_12 0 2055))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1749 2171 (by decide +kernel)) (Block.ok.part holds16_12 0 2055 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_10 1334 2586) (Block.part data16_11 0 1749))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1334 2586 (by decide +kernel)) (Block.ok.part holds16_11 0 1749 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_9 922 2997) (Block.part data16_10 0 1334))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 922 2997 (by decide +kernel)) (Block.ok.part holds16_10 0 1334 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_8 450 3470) (Block.part data16_9 0 922))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 450 3470 (by decide +kernel)) (Block.ok.part holds16_9 0 922 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 138 3782) (Block.part data16_8 0 450))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 138 3782 (by decide +kernel)) (Block.ok.part holds16_8 0 450 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_5 3807 113) (Block.add data16_6 (Block.part data16_7 0 138)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3807 113 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 138 (by decide +kernel))))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_4 3691 229) (Block.part data16_5 0 3807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 3691 229 (by decide +kernel)) (Block.ok.part holds16_5 0 3807 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_3 3612 307) (Block.part data16_4 0 3691))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3612 307 (by decide +kernel)) (Block.ok.part holds16_4 0 3691 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_2 3590 330) (Block.part data16_3 0 3612))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3590 330 (by decide +kernel)) (Block.ok.part holds16_3 0 3612 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_1 3686 234) (Block.part data16_2 0 3590))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 3686 234 (by decide +kernel)) (Block.ok.part holds16_2 0 3590 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_0 3806 113) (Block.part data16_1 0 3686))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_0 3806 113 (by decide +kernel)) (Block.ok.part holds16_1 0 3686 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.part data16_0 0 3806)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_0 0 3806 (by decide +kernel))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_25 2996 909) data15_26)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 2996 909 (by decide +kernel)) holds15_26)
