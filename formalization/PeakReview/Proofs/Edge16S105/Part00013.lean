module

public import PeakReview.Proofs.Edge16S105.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,716 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S105
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_37 : Block.ok 16 data26_37 :=
  Block.pass (b := (Block.add (Block.part data27_37 1323 2649) (Block.part data27_38 0 894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_37 1323 2649 (by decide +kernel)) (Block.ok.part holds27_38 0 894 (by decide +kernel)))

theorem holds26_36 : Block.ok 16 data26_36 :=
  Block.pass (b := (Block.add (Block.part data27_36 1468 2505) (Block.part data27_37 0 1323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_36 1468 2505 (by decide +kernel)) (Block.ok.part holds27_37 0 1323 (by decide +kernel)))

theorem holds26_35 : Block.ok 16 data26_35 :=
  Block.pass (b := (Block.add (Block.part data27_35 1576 2397) (Block.part data27_36 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_35 1576 2397 (by decide +kernel)) (Block.ok.part holds27_36 0 1468 (by decide +kernel)))

theorem holds26_34 : Block.ok 16 data26_34 :=
  Block.pass (b := (Block.add (Block.part data27_34 1582 2390) (Block.part data27_35 0 1576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_34 1582 2390 (by decide +kernel)) (Block.ok.part holds27_35 0 1576 (by decide +kernel)))

theorem holds26_33 : Block.ok 16 data26_33 :=
  Block.pass (b := (Block.add (Block.part data27_33 1494 2479) (Block.part data27_34 0 1582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_33 1494 2479 (by decide +kernel)) (Block.ok.part holds27_34 0 1582 (by decide +kernel)))

theorem holds26_32 : Block.ok 16 data26_32 :=
  Block.pass (b := (Block.add (Block.part data27_32 1533 2440) (Block.part data27_33 0 1494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_32 1533 2440 (by decide +kernel)) (Block.ok.part holds27_33 0 1494 (by decide +kernel)))

theorem holds26_31 : Block.ok 16 data26_31 :=
  Block.pass (b := (Block.add (Block.part data27_31 1685 2287) (Block.part data27_32 0 1533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_31 1685 2287 (by decide +kernel)) (Block.ok.part holds27_32 0 1533 (by decide +kernel)))

theorem holds26_30 : Block.ok 16 data26_30 :=
  Block.pass (b := (Block.add (Block.part data27_30 1904 2069) (Block.part data27_31 0 1685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_30 1904 2069 (by decide +kernel)) (Block.ok.part holds27_31 0 1685 (by decide +kernel)))

theorem holds26_29 : Block.ok 16 data26_29 :=
  Block.pass (b := (Block.add (Block.part data27_29 1977 1996) (Block.part data27_30 0 1904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_29 1977 1996 (by decide +kernel)) (Block.ok.part holds27_30 0 1904 (by decide +kernel)))

theorem holds26_28 : Block.ok 16 data26_28 :=
  Block.pass (b := (Block.add (Block.part data27_28 1825 2147) (Block.part data27_29 0 1977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_28 1825 2147 (by decide +kernel)) (Block.ok.part holds27_29 0 1977 (by decide +kernel)))

theorem holds26_27 : Block.ok 16 data26_27 :=
  Block.pass (b := (Block.add (Block.part data27_27 1671 2302) (Block.part data27_28 0 1825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_27 1671 2302 (by decide +kernel)) (Block.ok.part holds27_28 0 1825 (by decide +kernel)))

theorem holds26_26 : Block.ok 16 data26_26 :=
  Block.pass (b := (Block.add (Block.part data27_26 1403 2570) (Block.part data27_27 0 1671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_26 1403 2570 (by decide +kernel)) (Block.ok.part holds27_27 0 1671 (by decide +kernel)))

theorem holds26_25 : Block.ok 16 data26_25 :=
  Block.pass (b := (Block.add (Block.part data27_25 1344 2628) (Block.part data27_26 0 1403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_25 1344 2628 (by decide +kernel)) (Block.ok.part holds27_26 0 1403 (by decide +kernel)))

theorem holds26_24 : Block.ok 16 data26_24 :=
  Block.pass (b := (Block.add (Block.part data27_24 1458 2515) (Block.part data27_25 0 1344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_24 1458 2515 (by decide +kernel)) (Block.ok.part holds27_25 0 1344 (by decide +kernel)))

theorem holds26_23 : Block.ok 16 data26_23 :=
  Block.pass (b := (Block.add (Block.part data27_23 1778 2195) (Block.part data27_24 0 1458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_23 1778 2195 (by decide +kernel)) (Block.ok.part holds27_24 0 1458 (by decide +kernel)))

theorem holds26_22 : Block.ok 16 data26_22 :=
  Block.pass (b := (Block.add (Block.part data27_22 1971 2001) (Block.part data27_23 0 1778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_22 1971 2001 (by decide +kernel)) (Block.ok.part holds27_23 0 1778 (by decide +kernel)))

theorem holds26_21 : Block.ok 16 data26_21 :=
  Block.pass (b := (Block.add (Block.part data27_21 2026 1947) (Block.part data27_22 0 1971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_21 2026 1947 (by decide +kernel)) (Block.ok.part holds27_22 0 1971 (by decide +kernel)))

theorem holds26_20 : Block.ok 16 data26_20 :=
  Block.pass (b := (Block.add (Block.part data27_20 1961 2011) (Block.part data27_21 0 2026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_20 1961 2011 (by decide +kernel)) (Block.ok.part holds27_21 0 2026 (by decide +kernel)))

theorem holds26_19 : Block.ok 16 data26_19 :=
  Block.pass (b := (Block.add (Block.part data27_19 1951 2022) (Block.part data27_20 0 1961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_19 1951 2022 (by decide +kernel)) (Block.ok.part holds27_20 0 1961 (by decide +kernel)))

theorem holds26_18 : Block.ok 16 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_18 1678 2295) (Block.part data27_19 0 1951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_18 1678 2295 (by decide +kernel)) (Block.ok.part holds27_19 0 1951 (by decide +kernel)))

theorem holds26_17 : Block.ok 16 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_17 1441 2531) (Block.part data27_18 0 1678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_17 1441 2531 (by decide +kernel)) (Block.ok.part holds27_18 0 1678 (by decide +kernel)))

theorem holds26_16 : Block.ok 16 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_16 1131 2842) (Block.part data27_17 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_16 1131 2842 (by decide +kernel)) (Block.ok.part holds27_17 0 1441 (by decide +kernel)))

theorem holds26_15 : Block.ok 16 data26_15 :=
  Block.pass (b := (Block.add (Block.part data27_15 815 3158) (Block.part data27_16 0 1131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 815 3158 (by decide +kernel)) (Block.ok.part holds27_16 0 1131 (by decide +kernel)))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_14 458 3514) (Block.part data27_15 0 815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_14 458 3514 (by decide +kernel)) (Block.ok.part holds27_15 0 815 (by decide +kernel)))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_13 147 3826) (Block.part data27_14 0 458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 147 3826 (by decide +kernel)) (Block.ok.part holds27_14 0 458 (by decide +kernel)))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_11 3925 47) (Block.add data27_12 (Block.part data27_13 0 147)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 3925 47 (by decide +kernel)) (Block.ok.add holds27_12 (Block.ok.part holds27_13 0 147 (by decide +kernel))))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_10 3772 201) (Block.part data27_11 0 3925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 3772 201 (by decide +kernel)) (Block.ok.part holds27_11 0 3925 (by decide +kernel)))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_9 3719 254) (Block.part data27_10 0 3772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 3719 254 (by decide +kernel)) (Block.ok.part holds27_10 0 3772 (by decide +kernel)))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_8 3710 262) (Block.part data27_9 0 3719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 3710 262 (by decide +kernel)) (Block.ok.part holds27_9 0 3719 (by decide +kernel)))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_7 3636 337) (Block.part data27_8 0 3710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 3636 337 (by decide +kernel)) (Block.ok.part holds27_8 0 3710 (by decide +kernel)))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_6 3609 364) (Block.part data27_7 0 3636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 3609 364 (by decide +kernel)) (Block.ok.part holds27_7 0 3636 (by decide +kernel)))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_5 3759 213) (Block.part data27_6 0 3609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 3759 213 (by decide +kernel)) (Block.ok.part holds27_6 0 3609 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_4 3785 188) (Block.part data27_5 0 3759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 3785 188 (by decide +kernel)) (Block.ok.part holds27_5 0 3759 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_3 3780 193) (Block.part data27_4 0 3785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 3780 193 (by decide +kernel)) (Block.ok.part holds27_4 0 3785 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_2 3814 158) (Block.part data27_3 0 3780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 3814 158 (by decide +kernel)) (Block.ok.part holds27_3 0 3780 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 3813 160) (Block.part data27_2 0 3814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 3813 160 (by decide +kernel)) (Block.ok.part holds27_2 0 3814 (by decide +kernel)))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 3749 223) (Block.part data27_1 0 3813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3749 223 (by decide +kernel)) (Block.ok.part holds27_1 0 3813 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 3749)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 3749 (by decide +kernel))

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.part data26_39 66 3925)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_39 66 3925 (by decide +kernel))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.add (Block.part data26_38 295 3695) (Block.part data26_39 0 66))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_38 295 3695 (by decide +kernel)) (Block.ok.part holds26_39 0 66 (by decide +kernel)))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part data26_37 345 3645) (Block.part data26_38 0 295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_37 345 3645 (by decide +kernel)) (Block.ok.part holds26_38 0 295 (by decide +kernel)))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part data26_36 68 3922) (Block.part data26_37 0 345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_36 68 3922 (by decide +kernel)) (Block.ok.part holds26_37 0 345 (by decide +kernel)))
