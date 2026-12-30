module

public import PeakReview.Proofs.Edge20S009.Part00020

/-! Terminal root 20. The kernel checks every transition on 167,186 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.part data20_4 4 3340)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 4 3340 (by decide +kernel))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 763 3243) (Block.part data20_4 0 4))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 763 3243 (by decide +kernel)) (Block.ok.part holds20_4 0 4 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 1495 2510) (Block.part data20_3 0 763))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1495 2510 (by decide +kernel)) (Block.ok.part holds20_3 0 763 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2285 1721) (Block.part data20_2 0 1495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2285 1721 (by decide +kernel)) (Block.ok.part holds20_2 0 1495 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3080 925) (Block.part data20_1 0 2285))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3080 925 (by decide +kernel)) (Block.ok.part holds20_1 0 2285 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3080)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3080 (by decide +kernel))

theorem holds18_39 : Block.ok 20 data18_39 :=
  Block.pass (b := (Block.part data19_33 845 3152)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_33 845 3152 (by decide +kernel))

theorem holds18_38 : Block.ok 20 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_32 1604 2392) (Block.part data19_33 0 845))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 1604 2392 (by decide +kernel)) (Block.ok.part holds19_33 0 845 (by decide +kernel)))

theorem holds18_37 : Block.ok 20 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_31 2136 1860) (Block.part data19_32 0 1604))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 2136 1860 (by decide +kernel)) (Block.ok.part holds19_32 0 1604 (by decide +kernel)))

theorem holds18_36 : Block.ok 20 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_30 2520 1476) (Block.part data19_31 0 2136))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2520 1476 (by decide +kernel)) (Block.ok.part holds19_31 0 2136 (by decide +kernel)))

theorem holds18_35 : Block.ok 20 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_29 2872 1124) (Block.part data19_30 0 2520))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2872 1124 (by decide +kernel)) (Block.ok.part holds19_30 0 2520 (by decide +kernel)))

theorem holds18_34 : Block.ok 20 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_28 3473 523) (Block.part data19_29 0 2872))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 3473 523 (by decide +kernel)) (Block.ok.part holds19_29 0 2872 (by decide +kernel)))

theorem holds18_33 : Block.ok 20 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_27 3907 89) (Block.part data19_28 0 3473))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 3907 89 (by decide +kernel)) (Block.ok.part holds19_28 0 3473 (by decide +kernel)))

theorem holds18_32 : Block.ok 20 data18_32 :=
  Block.pass (b := (Block.part data19_27 347 3560)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_27 347 3560 (by decide +kernel))

theorem holds18_31 : Block.ok 20 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_26 1004 2992) (Block.part data19_27 0 347))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 1004 2992 (by decide +kernel)) (Block.ok.part holds19_27 0 347 (by decide +kernel)))

theorem holds18_30 : Block.ok 20 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_25 1579 2417) (Block.part data19_26 0 1004))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 1579 2417 (by decide +kernel)) (Block.ok.part holds19_26 0 1004 (by decide +kernel)))

theorem holds18_29 : Block.ok 20 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_24 2108 1888) (Block.part data19_25 0 1579))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2108 1888 (by decide +kernel)) (Block.ok.part holds19_25 0 1579 (by decide +kernel)))

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_23 2720 1276) (Block.part data19_24 0 2108))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 2720 1276 (by decide +kernel)) (Block.ok.part holds19_24 0 2108 (by decide +kernel)))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_22 3228 768) (Block.part data19_23 0 2720))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3228 768 (by decide +kernel)) (Block.ok.part holds19_23 0 2720 (by decide +kernel)))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_21 3677 319) (Block.part data19_22 0 3228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3677 319 (by decide +kernel)) (Block.ok.part holds19_22 0 3228 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.part data19_21 117 3560)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_21 117 3560 (by decide +kernel))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_20 635 3361) (Block.part data19_21 0 117))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 635 3361 (by decide +kernel)) (Block.ok.part holds19_21 0 117 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_19 1210 2786) (Block.part data19_20 0 635))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1210 2786 (by decide +kernel)) (Block.ok.part holds19_20 0 635 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_18 1614 2382) (Block.part data19_19 0 1210))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1614 2382 (by decide +kernel)) (Block.ok.part holds19_19 0 1210 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_17 2159 1837) (Block.part data19_18 0 1614))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2159 1837 (by decide +kernel)) (Block.ok.part holds19_18 0 1614 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_16 3017 980) (Block.part data19_17 0 2159))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 3017 980 (by decide +kernel)) (Block.ok.part holds19_17 0 2159 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.part data19_16 67 2950)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_16 67 2950 (by decide +kernel))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_15 1162 2834) (Block.part data19_16 0 67))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 1162 2834 (by decide +kernel)) (Block.ok.part holds19_16 0 67 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_14 2363 1633) (Block.part data19_15 0 1162))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2363 1633 (by decide +kernel)) (Block.ok.part holds19_15 0 1162 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_13 3500 496) (Block.part data19_14 0 2363))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3500 496 (by decide +kernel)) (Block.ok.part holds19_14 0 2363 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.part data19_13 622 2878)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_13 622 2878 (by decide +kernel))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_12 1635 2361) (Block.part data19_13 0 622))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1635 2361 (by decide +kernel)) (Block.ok.part holds19_13 0 622 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_11 2325 1671) (Block.part data19_12 0 1635))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2325 1671 (by decide +kernel)) (Block.ok.part holds19_12 0 1635 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_10 2858 1138) (Block.part data19_11 0 2325))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 2858 1138 (by decide +kernel)) (Block.ok.part holds19_11 0 2325 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_9 3381 615) (Block.part data19_10 0 2858))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3381 615 (by decide +kernel)) (Block.ok.part holds19_10 0 2858 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_8 3881 115) (Block.part data19_9 0 3381))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3881 115 (by decide +kernel)) (Block.ok.part holds19_9 0 3381 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.part data19_8 330 3551)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_8 330 3551 (by decide +kernel))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 641 3355) (Block.part data19_8 0 330))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 641 3355 (by decide +kernel)) (Block.ok.part holds19_8 0 330 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 969 3027) (Block.part data19_7 0 641))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 969 3027 (by decide +kernel)) (Block.ok.part holds19_7 0 641 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 1289 2707) (Block.part data19_6 0 969))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1289 2707 (by decide +kernel)) (Block.ok.part holds19_6 0 969 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 1509 2487) (Block.part data19_5 0 1289))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1509 2487 (by decide +kernel)) (Block.ok.part holds19_5 0 1289 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 1826 2170) (Block.part data19_4 0 1509))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1826 2170 (by decide +kernel)) (Block.ok.part holds19_4 0 1509 (by decide +kernel)))
