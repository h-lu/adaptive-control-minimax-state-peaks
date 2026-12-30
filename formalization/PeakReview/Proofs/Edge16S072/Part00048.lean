module

public import PeakReview.Proofs.Edge16S072.Part00041

/-! Terminal root 16. The kernel checks every transition on 168,001 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S072
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_34 3703 301) (Block.add data19_35 (Block.part data19_36 0 261)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 3703 301 (by decide +kernel)) (Block.ok.add holds19_35 (Block.ok.part holds19_36 0 261 (by decide +kernel))))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_33 3112 891) (Block.part data19_34 0 3703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 3112 891 (by decide +kernel)) (Block.ok.part holds19_34 0 3703 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_32 2517 1487) (Block.part data19_33 0 3112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 2517 1487 (by decide +kernel)) (Block.ok.part holds19_33 0 3112 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_31 1704 2300) (Block.part data19_32 0 2517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 1704 2300 (by decide +kernel)) (Block.ok.part holds19_32 0 2517 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_30 1046 2957) (Block.part data19_31 0 1704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 1046 2957 (by decide +kernel)) (Block.ok.part holds19_31 0 1704 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_29 416 3588) (Block.part data19_30 0 1046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 416 3588 (by decide +kernel)) (Block.ok.part holds19_30 0 1046 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_27 3682 322) (Block.add data19_28 (Block.part data19_29 0 416)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 3682 322 (by decide +kernel)) (Block.ok.add holds19_28 (Block.ok.part holds19_29 0 416 (by decide +kernel))))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_26 3007 997) (Block.part data19_27 0 3682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 3007 997 (by decide +kernel)) (Block.ok.part holds19_27 0 3682 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_25 2455 1548) (Block.part data19_26 0 3007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 2455 1548 (by decide +kernel)) (Block.ok.part holds19_26 0 3007 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_24 1922 2082) (Block.part data19_25 0 2455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 1922 2082 (by decide +kernel)) (Block.ok.part holds19_25 0 2455 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_23 1299 2704) (Block.part data19_24 0 1922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 1299 2704 (by decide +kernel)) (Block.ok.part holds19_24 0 1922 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_22 651 3353) (Block.part data19_23 0 1299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 651 3353 (by decide +kernel)) (Block.ok.part holds19_23 0 1299 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 177 3827) (Block.part data19_22 0 651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 177 3827 (by decide +kernel)) (Block.ok.part holds19_22 0 651 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_19 3673 331) (Block.add data19_20 (Block.part data19_21 0 177)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 3673 331 (by decide +kernel)) (Block.ok.add holds19_20 (Block.ok.part holds19_21 0 177 (by decide +kernel))))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_18 3160 843) (Block.part data19_19 0 3673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 3160 843 (by decide +kernel)) (Block.ok.part holds19_19 0 3673 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_17 2640 1364) (Block.part data19_18 0 3160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2640 1364 (by decide +kernel)) (Block.ok.part holds19_18 0 3160 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_16 2087 1917) (Block.part data19_17 0 2640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2087 1917 (by decide +kernel)) (Block.ok.part holds19_17 0 2640 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_15 1567 2436) (Block.part data19_16 0 2087))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 1567 2436 (by decide +kernel)) (Block.ok.part holds19_16 0 2087 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_14 1201 2803) (Block.part data19_15 0 1567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 1201 2803 (by decide +kernel)) (Block.ok.part holds19_15 0 1567 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 851 3153) (Block.part data19_14 0 1201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 851 3153 (by decide +kernel)) (Block.ok.part holds19_14 0 1201 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 419 3584) (Block.part data19_13 0 851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 419 3584 (by decide +kernel)) (Block.ok.part holds19_13 0 851 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 13 3991) (Block.part data19_12 0 419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 13 3991 (by decide +kernel)) (Block.ok.part holds19_12 0 419 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 3552 452) (Block.add data19_10 (Block.part data19_11 0 13)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3552 452 (by decide +kernel)) (Block.ok.add holds19_10 (Block.ok.part holds19_11 0 13 (by decide +kernel))))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 3028 976) (Block.part data19_9 0 3552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3028 976 (by decide +kernel)) (Block.ok.part holds19_9 0 3552 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 2458 1545) (Block.part data19_8 0 3028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2458 1545 (by decide +kernel)) (Block.ok.part holds19_8 0 3028 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 2144 1860) (Block.part data19_7 0 2458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2144 1860 (by decide +kernel)) (Block.ok.part holds19_7 0 2458 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 1915 2088) (Block.part data19_6 0 2144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 1915 2088 (by decide +kernel)) (Block.ok.part holds19_6 0 2144 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 1667 2337) (Block.part data19_5 0 1915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1667 2337 (by decide +kernel)) (Block.ok.part holds19_5 0 1915 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1325 2679) (Block.part data19_4 0 1667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1325 2679 (by decide +kernel)) (Block.ok.part holds19_4 0 1667 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 829 3174) (Block.part data19_3 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 829 3174 (by decide +kernel)) (Block.ok.part holds19_3 0 1325 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 369 3635) (Block.part data19_2 0 829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 369 3635 (by decide +kernel)) (Block.ok.part holds19_2 0 829 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 369 (by decide +kernel)))

theorem holds17_64 : Block.ok 16 data17_64 :=
  Block.pass (b := (Block.add (Block.part data18_82 2498 1496) data18_83)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_82 2498 1496 (by decide +kernel)) holds18_83)

theorem holds17_63 : Block.ok 16 data17_63 :=
  Block.pass (b := (Block.add (Block.part data18_81 1177 2816) (Block.part data18_82 0 2498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_81 1177 2816 (by decide +kernel)) (Block.ok.part holds18_82 0 2498 (by decide +kernel)))

theorem holds17_62 : Block.ok 16 data17_62 :=
  Block.pass (b := (Block.add (Block.part data18_79 3889 104) (Block.add data18_80 (Block.part data18_81 0 1177)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_79 3889 104 (by decide +kernel)) (Block.ok.add holds18_80 (Block.ok.part holds18_81 0 1177 (by decide +kernel))))

theorem holds17_61 : Block.ok 16 data17_61 :=
  Block.pass (b := (Block.add (Block.part data18_78 2535 1459) (Block.part data18_79 0 3889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_78 2535 1459 (by decide +kernel)) (Block.ok.part holds18_79 0 3889 (by decide +kernel)))

theorem holds17_60 : Block.ok 16 data17_60 :=
  Block.pass (b := (Block.add (Block.part data18_77 1238 2755) (Block.part data18_78 0 2535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_77 1238 2755 (by decide +kernel)) (Block.ok.part holds18_78 0 2535 (by decide +kernel)))

theorem holds17_59 : Block.ok 16 data17_59 :=
  Block.pass (b := (Block.add (Block.part data18_75 3972 21) (Block.add data18_76 (Block.part data18_77 0 1238)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_75 3972 21 (by decide +kernel)) (Block.ok.add holds18_76 (Block.ok.part holds18_77 0 1238 (by decide +kernel))))

theorem holds17_58 : Block.ok 16 data17_58 :=
  Block.pass (b := (Block.add (Block.part data18_74 2646 1348) (Block.part data18_75 0 3972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_74 2646 1348 (by decide +kernel)) (Block.ok.part holds18_75 0 3972 (by decide +kernel)))

theorem holds17_57 : Block.ok 16 data17_57 :=
  Block.pass (b := (Block.add (Block.part data18_73 1325 2668) (Block.part data18_74 0 2646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_73 1325 2668 (by decide +kernel)) (Block.ok.part holds18_74 0 2646 (by decide +kernel)))

theorem holds17_56 : Block.ok 16 data17_56 :=
  Block.pass (b := (Block.add (Block.part data18_72 56 3938) (Block.part data18_73 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_72 56 3938 (by decide +kernel)) (Block.ok.part holds18_73 0 1325 (by decide +kernel)))

theorem holds17_55 : Block.ok 16 data17_55 :=
  Block.pass (b := (Block.add (Block.part data18_70 2687 1307) (Block.add data18_71 (Block.part data18_72 0 56)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_70 2687 1307 (by decide +kernel)) (Block.ok.add holds18_71 (Block.ok.part holds18_72 0 56 (by decide +kernel))))
