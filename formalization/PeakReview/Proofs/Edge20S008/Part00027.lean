module

public import PeakReview.Proofs.Edge20S008.Part00020

/-! Terminal root 20. The kernel checks every transition on 167,347 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.part data20_10 625 2629)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_10 625 2629 (by decide +kernel))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_9 1853 2167) (Block.part data20_10 0 625))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1853 2167 (by decide +kernel)) (Block.ok.part holds20_10 0 625 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_8 3015 1005) (Block.part data20_9 0 1853))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3015 1005 (by decide +kernel)) (Block.ok.part holds20_9 0 1853 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.part data20_8 2 3013)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_8 2 3013 (by decide +kernel))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_7 1107 2913) (Block.part data20_8 0 2))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1107 2913 (by decide +kernel)) (Block.ok.part holds20_8 0 2 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_6 2315 1706) (Block.part data20_7 0 1107))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2315 1706 (by decide +kernel)) (Block.ok.part holds20_7 0 1107 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_5 3505 515) (Block.part data20_6 0 2315))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3505 515 (by decide +kernel)) (Block.ok.part holds20_6 0 2315 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.part data20_5 513 2992)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_5 513 2992 (by decide +kernel))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 1417 2603) (Block.part data20_5 0 513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1417 2603 (by decide +kernel)) (Block.ok.part holds20_5 0 513 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 2540 1481) (Block.part data20_4 0 1417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2540 1481 (by decide +kernel)) (Block.ok.part holds20_4 0 1417 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 3624 396) (Block.part data20_3 0 2540))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3624 396 (by decide +kernel)) (Block.ok.part holds20_3 0 2540 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.part data20_2 812 2812)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 812 2812 (by decide +kernel))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1964 2056) (Block.part data20_2 0 812))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1964 2056 (by decide +kernel)) (Block.ok.part holds20_2 0 812 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3017 1003) (Block.part data20_1 0 1964))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3017 1003 (by decide +kernel)) (Block.ok.part holds20_1 0 1964 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3017)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3017 (by decide +kernel))

theorem holds18_43 : Block.ok 20 data18_43 :=
  Block.pass (b := (Block.part data19_38 312 3643)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_38 312 3643 (by decide +kernel))

theorem holds18_42 : Block.ok 20 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_37 503 3452) (Block.part data19_38 0 312))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 503 3452 (by decide +kernel)) (Block.ok.part holds19_38 0 312 (by decide +kernel)))

theorem holds18_41 : Block.ok 20 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_36 668 3287) (Block.part data19_37 0 503))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 668 3287 (by decide +kernel)) (Block.ok.part holds19_37 0 503 (by decide +kernel)))

theorem holds18_40 : Block.ok 20 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_35 837 3118) (Block.part data19_36 0 668))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 837 3118 (by decide +kernel)) (Block.ok.part holds19_36 0 668 (by decide +kernel)))

theorem holds18_39 : Block.ok 20 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_34 1027 2927) (Block.part data19_35 0 837))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 1027 2927 (by decide +kernel)) (Block.ok.part holds19_35 0 837 (by decide +kernel)))

theorem holds18_38 : Block.ok 20 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_33 1217 2738) (Block.part data19_34 0 1027))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 1217 2738 (by decide +kernel)) (Block.ok.part holds19_34 0 1027 (by decide +kernel)))

theorem holds18_37 : Block.ok 20 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_32 1465 2490) (Block.part data19_33 0 1217))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 1465 2490 (by decide +kernel)) (Block.ok.part holds19_33 0 1217 (by decide +kernel)))

theorem holds18_36 : Block.ok 20 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_31 1576 2379) (Block.part data19_32 0 1465))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 1576 2379 (by decide +kernel)) (Block.ok.part holds19_32 0 1465 (by decide +kernel)))

theorem holds18_35 : Block.ok 20 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_30 1736 2218) (Block.part data19_31 0 1576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 1736 2218 (by decide +kernel)) (Block.ok.part holds19_31 0 1576 (by decide +kernel)))

theorem holds18_34 : Block.ok 20 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_29 1880 2075) (Block.part data19_30 0 1736))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 1880 2075 (by decide +kernel)) (Block.ok.part holds19_30 0 1736 (by decide +kernel)))

theorem holds18_33 : Block.ok 20 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_28 1985 1970) (Block.part data19_29 0 1880))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1985 1970 (by decide +kernel)) (Block.ok.part holds19_29 0 1880 (by decide +kernel)))

theorem holds18_32 : Block.ok 20 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_27 2132 1823) (Block.part data19_28 0 1985))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 2132 1823 (by decide +kernel)) (Block.ok.part holds19_28 0 1985 (by decide +kernel)))

theorem holds18_31 : Block.ok 20 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_26 2166 1788) (Block.part data19_27 0 2132))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 2166 1788 (by decide +kernel)) (Block.ok.part holds19_27 0 2132 (by decide +kernel)))

theorem holds18_30 : Block.ok 20 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_25 2243 1712) (Block.part data19_26 0 2166))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 2243 1712 (by decide +kernel)) (Block.ok.part holds19_26 0 2166 (by decide +kernel)))

theorem holds18_29 : Block.ok 20 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_24 2442 1513) (Block.part data19_25 0 2243))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 2442 1513 (by decide +kernel)) (Block.ok.part holds19_25 0 2243 (by decide +kernel)))

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_23 2735 1220) (Block.part data19_24 0 2442))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 2735 1220 (by decide +kernel)) (Block.ok.part holds19_24 0 2442 (by decide +kernel)))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_22 3122 833) (Block.part data19_23 0 2735))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3122 833 (by decide +kernel)) (Block.ok.part holds19_23 0 2735 (by decide +kernel)))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_21 3510 444) (Block.part data19_22 0 3122))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3510 444 (by decide +kernel)) (Block.ok.part holds19_22 0 3122 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.part data19_21 38 3472)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_21 38 3472 (by decide +kernel))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_20 591 3364) (Block.part data19_21 0 38))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 591 3364 (by decide +kernel)) (Block.ok.part holds19_21 0 38 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_19 1135 2820) (Block.part data19_20 0 591))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1135 2820 (by decide +kernel)) (Block.ok.part holds19_20 0 591 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_18 1860 2095) (Block.part data19_19 0 1135))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1860 2095 (by decide +kernel)) (Block.ok.part holds19_19 0 1135 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_17 2595 1359) (Block.part data19_18 0 1860))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2595 1359 (by decide +kernel)) (Block.ok.part holds19_18 0 1860 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_16 3407 548) (Block.part data19_17 0 2595))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 3407 548 (by decide +kernel)) (Block.ok.part holds19_17 0 2595 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.part data19_16 456 2951)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_16 456 2951 (by decide +kernel))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_15 1495 2460) (Block.part data19_16 0 456))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 1495 2460 (by decide +kernel)) (Block.ok.part holds19_16 0 456 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_14 2495 1460) (Block.part data19_15 0 1495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2495 1460 (by decide +kernel)) (Block.ok.part holds19_15 0 1495 (by decide +kernel)))
