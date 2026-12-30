module

public import PeakReview.Proofs.Edge16S018.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,707 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S018
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part Edge16S018S000.data0_0 0 1849)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S018S000.holds0_0 0 1849 (by decide +kernel))

theorem holds24_44 : Block.ok 16 data24_44 :=
  Block.pass (b := (Block.add (Block.part data25_41 3562 455) data25_42)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_41 3562 455 (by decide +kernel)) holds25_42)

theorem holds24_43 : Block.ok 16 data24_43 :=
  Block.pass (b := (Block.add (Block.part data25_40 3029 988) (Block.part data25_41 0 3562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_40 3029 988 (by decide +kernel)) (Block.ok.part holds25_41 0 3562 (by decide +kernel)))

theorem holds24_42 : Block.ok 16 data24_42 :=
  Block.pass (b := (Block.add (Block.part data25_39 2576 1440) (Block.part data25_40 0 3029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_39 2576 1440 (by decide +kernel)) (Block.ok.part holds25_40 0 3029 (by decide +kernel)))

theorem holds24_41 : Block.ok 16 data24_41 :=
  Block.pass (b := (Block.add (Block.part data25_38 2435 1582) (Block.part data25_39 0 2576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_38 2435 1582 (by decide +kernel)) (Block.ok.part holds25_39 0 2576 (by decide +kernel)))

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part data25_37 2671 1346) (Block.part data25_38 0 2435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_37 2671 1346 (by decide +kernel)) (Block.ok.part holds25_38 0 2435 (by decide +kernel)))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part data25_36 2831 1186) (Block.part data25_37 0 2671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_36 2831 1186 (by decide +kernel)) (Block.ok.part holds25_37 0 2671 (by decide +kernel)))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part data25_35 2748 1268) (Block.part data25_36 0 2831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_35 2748 1268 (by decide +kernel)) (Block.ok.part holds25_36 0 2831 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part data25_34 2745 1272) (Block.part data25_35 0 2748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_34 2745 1272 (by decide +kernel)) (Block.ok.part holds25_35 0 2748 (by decide +kernel)))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part data25_33 2512 1505) (Block.part data25_34 0 2745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_33 2512 1505 (by decide +kernel)) (Block.ok.part holds25_34 0 2745 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part data25_32 2400 1617) (Block.part data25_33 0 2512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 2400 1617 (by decide +kernel)) (Block.ok.part holds25_33 0 2512 (by decide +kernel)))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part data25_31 2079 1937) (Block.part data25_32 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 2079 1937 (by decide +kernel)) (Block.ok.part holds25_32 0 2400 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part data25_30 1818 2199) (Block.part data25_31 0 2079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_30 1818 2199 (by decide +kernel)) (Block.ok.part holds25_31 0 2079 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part data25_29 1518 2499) (Block.part data25_30 0 1818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 1518 2499 (by decide +kernel)) (Block.ok.part holds25_30 0 1818 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part data25_28 1366 2651) (Block.part data25_29 0 1518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 1366 2651 (by decide +kernel)) (Block.ok.part holds25_29 0 1518 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part data25_27 1329 2687) (Block.part data25_28 0 1366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 1329 2687 (by decide +kernel)) (Block.ok.part holds25_28 0 1366 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_26 1402 2615) (Block.part data25_27 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 1402 2615 (by decide +kernel)) (Block.ok.part holds25_27 0 1329 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_25 1456 2561) (Block.part data25_26 0 1402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 1456 2561 (by decide +kernel)) (Block.ok.part holds25_26 0 1402 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_24 1358 2659) (Block.part data25_25 0 1456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 1358 2659 (by decide +kernel)) (Block.ok.part holds25_25 0 1456 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_23 947 3069) (Block.part data25_24 0 1358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 947 3069 (by decide +kernel)) (Block.ok.part holds25_24 0 1358 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_22 430 3587) (Block.part data25_23 0 947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 430 3587 (by decide +kernel)) (Block.ok.part holds25_23 0 947 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_21 87 3930) (Block.part data25_22 0 430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 87 3930 (by decide +kernel)) (Block.ok.part holds25_22 0 430 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_20 23 3994) (Block.part data25_21 0 87))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 23 3994 (by decide +kernel)) (Block.ok.part holds25_21 0 87 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_19 248 3768) (Block.part data25_20 0 23))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 248 3768 (by decide +kernel)) (Block.ok.part holds25_20 0 23 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_18 624 3393) (Block.part data25_19 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 624 3393 (by decide +kernel)) (Block.ok.part holds25_19 0 248 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_17 847 3170) (Block.part data25_18 0 624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 847 3170 (by decide +kernel)) (Block.ok.part holds25_18 0 624 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_16 1156 2861) (Block.part data25_17 0 847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 1156 2861 (by decide +kernel)) (Block.ok.part holds25_17 0 847 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_15 1462 2554) (Block.part data25_16 0 1156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 1462 2554 (by decide +kernel)) (Block.ok.part holds25_16 0 1156 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_14 1873 2144) (Block.part data25_15 0 1462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 1873 2144 (by decide +kernel)) (Block.ok.part holds25_15 0 1462 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_13 2549 1468) (Block.part data25_14 0 1873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 2549 1468 (by decide +kernel)) (Block.ok.part holds25_14 0 1873 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_12 3160 857) (Block.part data25_13 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 3160 857 (by decide +kernel)) (Block.ok.part holds25_13 0 2549 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_11 3778 238) (Block.part data25_12 0 3160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 3778 238 (by decide +kernel)) (Block.ok.part holds25_12 0 3160 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.part data25_11 283 3495)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_11 283 3495 (by decide +kernel))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_10 688 3329) (Block.part data25_11 0 283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 688 3329 (by decide +kernel)) (Block.ok.part holds25_11 0 283 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_9 1081 2936) (Block.part data25_10 0 688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 1081 2936 (by decide +kernel)) (Block.ok.part holds25_10 0 688 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_8 1485 2532) (Block.part data25_9 0 1081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 1485 2532 (by decide +kernel)) (Block.ok.part holds25_9 0 1081 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_7 2010 2006) (Block.part data25_8 0 1485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 2010 2006 (by decide +kernel)) (Block.ok.part holds25_8 0 1485 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_6 2522 1495) (Block.part data25_7 0 2010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 2522 1495 (by decide +kernel)) (Block.ok.part holds25_7 0 2010 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_5 3019 998) (Block.part data25_6 0 2522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 3019 998 (by decide +kernel)) (Block.ok.part holds25_6 0 2522 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_4 3607 410) (Block.part data25_5 0 3019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 3607 410 (by decide +kernel)) (Block.ok.part holds25_5 0 3019 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.part data25_4 161 3446)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_4 161 3446 (by decide +kernel))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 641 3375) (Block.part data25_4 0 161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 641 3375 (by decide +kernel)) (Block.ok.part holds25_4 0 161 (by decide +kernel)))
