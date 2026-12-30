module

public import PeakReview.Proofs.Edge20S001.Part00006

/-! Terminal root 20. The kernel checks every transition on 164,479 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.part data21_7 350 2878)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_7 350 2878 (by decide +kernel))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_6 1245 2597) (Block.part data21_7 0 350))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1245 2597 (by decide +kernel)) (Block.ok.part holds21_7 0 350 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_5 2501 1342) (Block.part data21_6 0 1245))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2501 1342 (by decide +kernel)) (Block.ok.part holds21_6 0 1245 (by decide +kernel)))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_4 3735 108) (Block.part data21_5 0 2501))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3735 108 (by decide +kernel)) (Block.ok.part holds21_5 0 2501 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.part data21_4 1090 2645)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 1090 2645 (by decide +kernel))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_3 2598 1245) (Block.part data21_4 0 1090))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2598 1245 (by decide +kernel)) (Block.ok.part holds21_4 0 1090 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.part data21_3 582 2016)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 582 2016 (by decide +kernel))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2136 1707) (Block.part data21_3 0 582))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2136 1707 (by decide +kernel)) (Block.ok.part holds21_3 0 582 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3458 385) (Block.part data21_2 0 2136))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3458 385 (by decide +kernel)) (Block.ok.part holds21_2 0 2136 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.part data21_1 1055 2403)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 1055 2403 (by decide +kernel))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2308 1534) (Block.part data21_1 0 1055))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2308 1534 (by decide +kernel)) (Block.ok.part holds21_1 0 1055 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2308)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2308 (by decide +kernel))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.part data20_18 192 3763)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_18 192 3763 (by decide +kernel))

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_17 654 3301) (Block.part data20_18 0 192))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 654 3301 (by decide +kernel)) (Block.ok.part holds20_18 0 192 (by decide +kernel)))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_16 1335 2620) (Block.part data20_17 0 654))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1335 2620 (by decide +kernel)) (Block.ok.part holds20_17 0 654 (by decide +kernel)))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_15 2257 1698) (Block.part data20_16 0 1335))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2257 1698 (by decide +kernel)) (Block.ok.part holds20_16 0 1335 (by decide +kernel)))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_14 3175 780) (Block.part data20_15 0 2257))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3175 780 (by decide +kernel)) (Block.ok.part holds20_15 0 2257 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.part data20_14 90 3085)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_14 90 3085 (by decide +kernel))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_13 880 3075) (Block.part data20_14 0 90))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 880 3075 (by decide +kernel)) (Block.ok.part holds20_14 0 90 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_12 1705 2250) (Block.part data20_13 0 880))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1705 2250 (by decide +kernel)) (Block.ok.part holds20_13 0 880 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_11 2577 1378) (Block.part data20_12 0 1705))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2577 1378 (by decide +kernel)) (Block.ok.part holds20_12 0 1705 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_10 3358 597) (Block.part data20_11 0 2577))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3358 597 (by decide +kernel)) (Block.ok.part holds20_11 0 2577 (by decide +kernel)))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.part data20_10 232 3126)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_10 232 3126 (by decide +kernel))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_9 1188 2766) (Block.part data20_10 0 232))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1188 2766 (by decide +kernel)) (Block.ok.part holds20_10 0 232 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_8 2302 1653) (Block.part data20_9 0 1188))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2302 1653 (by decide +kernel)) (Block.ok.part holds20_9 0 1188 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_7 3301 654) (Block.part data20_8 0 2302))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 3301 654 (by decide +kernel)) (Block.ok.part holds20_8 0 2302 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.part data20_7 244 3057)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_7 244 3057 (by decide +kernel))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_6 1330 2625) (Block.part data20_7 0 244))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1330 2625 (by decide +kernel)) (Block.ok.part holds20_7 0 244 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_5 2329 1626) (Block.part data20_6 0 1330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2329 1626 (by decide +kernel)) (Block.ok.part holds20_6 0 1330 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_4 3706 249) (Block.part data20_5 0 2329))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3706 249 (by decide +kernel)) (Block.ok.part holds20_5 0 2329 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.part data20_4 813 2893)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 813 2893 (by decide +kernel))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 1869 2086) (Block.part data20_4 0 813))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1869 2086 (by decide +kernel)) (Block.ok.part holds20_4 0 813 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 2999 956) (Block.part data20_3 0 1869))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2999 956 (by decide +kernel)) (Block.ok.part holds20_3 0 1869 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.part data20_2 417 2582)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 417 2582 (by decide +kernel))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1631 2324) (Block.part data20_2 0 417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1631 2324 (by decide +kernel)) (Block.ok.part holds20_2 0 417 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2772 1182) (Block.part data20_1 0 1631))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2772 1182 (by decide +kernel)) (Block.ok.part holds20_1 0 1631 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2772)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2772 (by decide +kernel))

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_23 3729 170) data19_24)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3729 170 (by decide +kernel)) holds19_24)

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_22 3576 323) (Block.part data19_23 0 3729))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3576 323 (by decide +kernel)) (Block.ok.part holds19_23 0 3729 (by decide +kernel)))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_21 3801 97) (Block.part data19_22 0 3576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3801 97 (by decide +kernel)) (Block.ok.part holds19_22 0 3576 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.part data19_21 270 3531)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_21 270 3531 (by decide +kernel))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_20 554 3345) (Block.part data19_21 0 270))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 554 3345 (by decide +kernel)) (Block.ok.part holds19_21 0 270 (by decide +kernel)))
