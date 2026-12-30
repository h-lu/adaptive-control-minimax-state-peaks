module

public import PeakReview.Proofs.Edge20S012.Part00020

/-! Terminal root 20. The kernel checks every transition on 166,444 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 2028 1912) (Block.part data19_5 0 1090))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2028 1912 (by decide +kernel)) (Block.ok.part holds19_5 0 1090 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 2861 1079) (Block.part data19_4 0 2028))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2861 1079 (by decide +kernel)) (Block.ok.part holds19_4 0 2028 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_2 3758 183) (Block.part data19_3 0 2861))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3758 183 (by decide +kernel)) (Block.ok.part holds19_3 0 2861 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.part data19_2 662 3096)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_2 662 3096 (by decide +kernel))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 1694 2246) (Block.part data19_2 0 662))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 1694 2246 (by decide +kernel)) (Block.ok.part holds19_2 0 662 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 2722 1218) (Block.part data19_1 0 1694))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 2722 1218 (by decide +kernel)) (Block.ok.part holds19_1 0 1694 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 2722)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 2722 (by decide +kernel))

theorem holds17_42 : Block.ok 20 data17_42 :=
  Block.pass (b := (Block.add (Block.part data18_39 3739 197) data18_40)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 3739 197 (by decide +kernel)) holds18_40)

theorem holds17_41 : Block.ok 20 data17_41 :=
  Block.pass (b := (Block.add (Block.part data18_38 3759 177) (Block.part data18_39 0 3739))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 3759 177 (by decide +kernel)) (Block.ok.part holds18_39 0 3739 (by decide +kernel)))

theorem holds17_40 : Block.ok 20 data17_40 :=
  Block.pass (b := (Block.part data18_38 118 3641)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_38 118 3641 (by decide +kernel))

theorem holds17_39 : Block.ok 20 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_37 428 3508) (Block.part data18_38 0 118))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 428 3508 (by decide +kernel)) (Block.ok.part holds18_38 0 118 (by decide +kernel)))

theorem holds17_38 : Block.ok 20 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_36 690 3246) (Block.part data18_37 0 428))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 690 3246 (by decide +kernel)) (Block.ok.part holds18_37 0 428 (by decide +kernel)))

theorem holds17_37 : Block.ok 20 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_35 1024 2912) (Block.part data18_36 0 690))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1024 2912 (by decide +kernel)) (Block.ok.part holds18_36 0 690 (by decide +kernel)))

theorem holds17_36 : Block.ok 20 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_34 1332 2604) (Block.part data18_35 0 1024))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1332 2604 (by decide +kernel)) (Block.ok.part holds18_35 0 1024 (by decide +kernel)))

theorem holds17_35 : Block.ok 20 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_33 1513 2423) (Block.part data18_34 0 1332))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 1513 2423 (by decide +kernel)) (Block.ok.part holds18_34 0 1332 (by decide +kernel)))

theorem holds17_34 : Block.ok 20 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_32 1780 2156) (Block.part data18_33 0 1513))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 1780 2156 (by decide +kernel)) (Block.ok.part holds18_33 0 1513 (by decide +kernel)))

theorem holds17_33 : Block.ok 20 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_31 2113 1823) (Block.part data18_32 0 1780))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 2113 1823 (by decide +kernel)) (Block.ok.part holds18_32 0 1780 (by decide +kernel)))

theorem holds17_32 : Block.ok 20 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_30 2250 1686) (Block.part data18_31 0 2113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2250 1686 (by decide +kernel)) (Block.ok.part holds18_31 0 2113 (by decide +kernel)))

theorem holds17_31 : Block.ok 20 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_29 2062 1874) (Block.part data18_30 0 2250))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 2062 1874 (by decide +kernel)) (Block.ok.part holds18_30 0 2250 (by decide +kernel)))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_28 1917 2019) (Block.part data18_29 0 2062))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 1917 2019 (by decide +kernel)) (Block.ok.part holds18_29 0 2062 (by decide +kernel)))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_27 1801 2135) (Block.part data18_28 0 1917))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 1801 2135 (by decide +kernel)) (Block.ok.part holds18_28 0 1917 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_26 1757 2179) (Block.part data18_27 0 1801))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 1757 2179 (by decide +kernel)) (Block.ok.part holds18_27 0 1801 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_25 1724 2212) (Block.part data18_26 0 1757))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1724 2212 (by decide +kernel)) (Block.ok.part holds18_26 0 1757 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_24 1800 2136) (Block.part data18_25 0 1724))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 1800 2136 (by decide +kernel)) (Block.ok.part holds18_25 0 1724 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_23 1945 1991) (Block.part data18_24 0 1800))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1945 1991 (by decide +kernel)) (Block.ok.part holds18_24 0 1800 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_22 2093 1843) (Block.part data18_23 0 1945))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2093 1843 (by decide +kernel)) (Block.ok.part holds18_23 0 1945 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_21 2339 1597) (Block.part data18_22 0 2093))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2339 1597 (by decide +kernel)) (Block.ok.part holds18_22 0 2093 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_20 2565 1370) (Block.part data18_21 0 2339))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2565 1370 (by decide +kernel)) (Block.ok.part holds18_21 0 2339 (by decide +kernel)))

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_19 2487 1449) (Block.part data18_20 0 2565))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 2487 1449 (by decide +kernel)) (Block.ok.part holds18_20 0 2565 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_18 2417 1519) (Block.part data18_19 0 2487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2417 1519 (by decide +kernel)) (Block.ok.part holds18_19 0 2487 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_17 2540 1396) (Block.part data18_18 0 2417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2540 1396 (by decide +kernel)) (Block.ok.part holds18_18 0 2417 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_16 2478 1458) (Block.part data18_17 0 2540))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 2478 1458 (by decide +kernel)) (Block.ok.part holds18_17 0 2540 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_15 2388 1548) (Block.part data18_16 0 2478))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2388 1548 (by decide +kernel)) (Block.ok.part holds18_16 0 2478 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_14 2365 1571) (Block.part data18_15 0 2388))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2365 1571 (by decide +kernel)) (Block.ok.part holds18_15 0 2388 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_13 2351 1585) (Block.part data18_14 0 2365))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 2351 1585 (by decide +kernel)) (Block.ok.part holds18_14 0 2365 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_12 2323 1613) (Block.part data18_13 0 2351))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2323 1613 (by decide +kernel)) (Block.ok.part holds18_13 0 2351 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_11 2457 1479) (Block.part data18_12 0 2323))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2457 1479 (by decide +kernel)) (Block.ok.part holds18_12 0 2323 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_10 2727 1209) (Block.part data18_11 0 2457))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2727 1209 (by decide +kernel)) (Block.ok.part holds18_11 0 2457 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_9 3063 873) (Block.part data18_10 0 2727))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3063 873 (by decide +kernel)) (Block.ok.part holds18_10 0 2727 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_8 3421 515) (Block.part data18_9 0 3063))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3421 515 (by decide +kernel)) (Block.ok.part holds18_9 0 3063 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_7 3828 108) (Block.part data18_8 0 3421))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3828 108 (by decide +kernel)) (Block.ok.part holds18_8 0 3421 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.part data18_7 178 3650)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds18_7 178 3650 (by decide +kernel))
