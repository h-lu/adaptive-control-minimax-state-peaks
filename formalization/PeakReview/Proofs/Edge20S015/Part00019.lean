module

public import PeakReview.Proofs.Edge20S015.Part00013

/-! Terminal root 20. The kernel checks every transition on 145,030 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S015
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_34 : Block.ok 20 data19_34 :=
  Block.pass (b := (Block.part data20_22 846 2892)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_22 846 2892 (by decide +kernel))

theorem holds19_33 : Block.ok 20 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_21 1925 1966) (Block.part data20_22 0 846))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 1925 1966 (by decide +kernel)) (Block.ok.part holds20_22 0 846 (by decide +kernel)))

theorem holds19_32 : Block.ok 20 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_20 2944 948) (Block.part data20_21 0 1925))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 2944 948 (by decide +kernel)) (Block.ok.part holds20_21 0 1925 (by decide +kernel)))

theorem holds19_31 : Block.ok 20 data19_31 :=
  Block.pass (b := (Block.part data20_20 216 2728)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_20 216 2728 (by decide +kernel))

theorem holds19_30 : Block.ok 20 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_19 1641 2250) (Block.part data20_20 0 216))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 1641 2250 (by decide +kernel)) (Block.ok.part holds20_20 0 216 (by decide +kernel)))

theorem holds19_29 : Block.ok 20 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_18 3143 748) (Block.part data20_19 0 1641))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3143 748 (by decide +kernel)) (Block.ok.part holds20_19 0 1641 (by decide +kernel)))

theorem holds19_28 : Block.ok 20 data19_28 :=
  Block.pass (b := (Block.part data20_18 765 2378)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_18 765 2378 (by decide +kernel))

theorem holds19_27 : Block.ok 20 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_17 2576 1316) (Block.part data20_18 0 765))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 2576 1316 (by decide +kernel)) (Block.ok.part holds20_18 0 765 (by decide +kernel)))

theorem holds19_26 : Block.ok 20 data19_26 :=
  Block.pass (b := (Block.part data20_17 435 2141)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_17 435 2141 (by decide +kernel))

theorem holds19_25 : Block.ok 20 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_16 1895 1996) (Block.part data20_17 0 435))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1895 1996 (by decide +kernel)) (Block.ok.part holds20_17 0 435 (by decide +kernel)))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_15 3391 501) (Block.part data20_16 0 1895))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3391 501 (by decide +kernel)) (Block.ok.part holds20_16 0 1895 (by decide +kernel)))

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.part data20_15 1254 2137)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_15 1254 2137 (by decide +kernel))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_14 2843 1048) (Block.part data20_15 0 1254))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2843 1048 (by decide +kernel)) (Block.ok.part holds20_15 0 1254 (by decide +kernel)))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.part data20_14 307 2536)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_14 307 2536 (by decide +kernel))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_13 1572 2320) (Block.part data20_14 0 307))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1572 2320 (by decide +kernel)) (Block.ok.part holds20_14 0 307 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_12 2956 935) (Block.part data20_13 0 1572))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2956 935 (by decide +kernel)) (Block.ok.part holds20_13 0 1572 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.part data20_12 337 2619)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_12 337 2619 (by decide +kernel))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_11 1588 2304) (Block.part data20_12 0 337))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1588 2304 (by decide +kernel)) (Block.ok.part holds20_12 0 337 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_10 2705 1186) (Block.part data20_11 0 1588))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2705 1186 (by decide +kernel)) (Block.ok.part holds20_11 0 1588 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_9 3713 178) (Block.part data20_10 0 2705))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3713 178 (by decide +kernel)) (Block.ok.part holds20_10 0 2705 (by decide +kernel)))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.part data20_9 867 2846)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_9 867 2846 (by decide +kernel))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_8 1783 2109) (Block.part data20_9 0 867))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1783 2109 (by decide +kernel)) (Block.ok.part holds20_9 0 867 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_7 2954 937) (Block.part data20_8 0 1783))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2954 937 (by decide +kernel)) (Block.ok.part holds20_8 0 1783 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.part data20_7 294 2660)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_7 294 2660 (by decide +kernel))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_6 1722 2170) (Block.part data20_7 0 294))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1722 2170 (by decide +kernel)) (Block.ok.part holds20_7 0 294 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_5 3104 787) (Block.part data20_6 0 1722))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3104 787 (by decide +kernel)) (Block.ok.part holds20_6 0 1722 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.part data20_5 566 2538)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_5 566 2538 (by decide +kernel))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_4 1778 2114) (Block.part data20_5 0 566))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1778 2114 (by decide +kernel)) (Block.ok.part holds20_5 0 566 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_3 3169 722) (Block.part data20_4 0 1778))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3169 722 (by decide +kernel)) (Block.ok.part holds20_4 0 1778 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.part data20_3 736 2433)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 736 2433 (by decide +kernel))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 2168 1724) (Block.part data20_3 0 736))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2168 1724 (by decide +kernel)) (Block.ok.part holds20_3 0 736 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 3566 325) (Block.part data20_2 0 2168))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3566 325 (by decide +kernel)) (Block.ok.part holds20_2 0 2168 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.part data20_1 1023 2543)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 1023 2543 (by decide +kernel))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2363 1528) (Block.part data20_1 0 1023))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2363 1528 (by decide +kernel)) (Block.ok.part holds20_1 0 1023 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2363)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2363 (by decide +kernel))

theorem holds18_51 : Block.ok 20 data18_51 :=
  Block.pass (b := (Block.part data19_40 1779 2252)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_40 1779 2252 (by decide +kernel))
