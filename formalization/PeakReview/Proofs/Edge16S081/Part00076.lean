module

public import PeakReview.Proofs.Edge16S081.Part00069

/-! Terminal root 16. The kernel checks every transition on 166,895 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_30 87 3900) (Block.part data19_31 0 901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 87 3900 (by decide +kernel)) (Block.ok.part holds19_31 0 901 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_28 3183 804) (Block.add data19_29 (Block.part data19_30 0 87)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 3183 804 (by decide +kernel)) (Block.ok.add holds19_29 (Block.ok.part holds19_30 0 87 (by decide +kernel))))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_27 2253 1734) (Block.part data19_28 0 3183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 2253 1734 (by decide +kernel)) (Block.ok.part holds19_28 0 3183 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_26 1388 2599) (Block.part data19_27 0 2253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 1388 2599 (by decide +kernel)) (Block.ok.part holds19_27 0 2253 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_25 620 3366) (Block.part data19_26 0 1388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 620 3366 (by decide +kernel)) (Block.ok.part holds19_26 0 1388 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_23 3760 227) (Block.add data19_24 (Block.part data19_25 0 620)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3760 227 (by decide +kernel)) (Block.ok.add holds19_24 (Block.ok.part holds19_25 0 620 (by decide +kernel))))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_22 2801 1186) (Block.part data19_23 0 3760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 2801 1186 (by decide +kernel)) (Block.ok.part holds19_23 0 3760 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_21 1916 2071) (Block.part data19_22 0 2801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1916 2071 (by decide +kernel)) (Block.ok.part holds19_22 0 2801 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_20 912 3075) (Block.part data19_21 0 1916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 912 3075 (by decide +kernel)) (Block.ok.part holds19_21 0 1916 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_18 3945 42) (Block.add data19_19 (Block.part data19_20 0 912)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 3945 42 (by decide +kernel)) (Block.ok.add holds19_19 (Block.ok.part holds19_20 0 912 (by decide +kernel))))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_17 3198 789) (Block.part data19_18 0 3945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 3198 789 (by decide +kernel)) (Block.ok.part holds19_18 0 3945 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_16 2500 1486) (Block.part data19_17 0 3198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2500 1486 (by decide +kernel)) (Block.ok.part holds19_17 0 3198 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_15 1741 2246) (Block.part data19_16 0 2500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 1741 2246 (by decide +kernel)) (Block.ok.part holds19_16 0 2500 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_14 961 3026) (Block.part data19_15 0 1741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 961 3026 (by decide +kernel)) (Block.ok.part holds19_15 0 1741 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_13 283 3704) (Block.part data19_14 0 961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 283 3704 (by decide +kernel)) (Block.ok.part holds19_14 0 961 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 3560 427) (Block.add data19_12 (Block.part data19_13 0 283)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 3560 427 (by decide +kernel)) (Block.ok.add holds19_12 (Block.ok.part holds19_13 0 283 (by decide +kernel))))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 2940 1047) (Block.part data19_11 0 3560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 2940 1047 (by decide +kernel)) (Block.ok.part holds19_11 0 3560 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 2136 1851) (Block.part data19_10 0 2940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2136 1851 (by decide +kernel)) (Block.ok.part holds19_10 0 2940 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 1347 2639) (Block.part data19_9 0 2136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1347 2639 (by decide +kernel)) (Block.ok.part holds19_9 0 2136 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 492 3495) (Block.part data19_8 0 1347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 492 3495 (by decide +kernel)) (Block.ok.part holds19_8 0 1347 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 3739 248) (Block.add data19_6 (Block.part data19_7 0 492)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3739 248 (by decide +kernel)) (Block.ok.add holds19_6 (Block.ok.part holds19_7 0 492 (by decide +kernel))))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 3060 927) (Block.part data19_5 0 3739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3060 927 (by decide +kernel)) (Block.ok.part holds19_5 0 3739 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 2340 1647) (Block.part data19_4 0 3060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2340 1647 (by decide +kernel)) (Block.ok.part holds19_4 0 3060 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1526 2461) (Block.part data19_3 0 2340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1526 2461 (by decide +kernel)) (Block.ok.part holds19_3 0 2340 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 737 3250) (Block.part data19_2 0 1526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 737 3250 (by decide +kernel)) (Block.ok.part holds19_2 0 1526 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 737 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_39 2885 1105) data18_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 2885 1105 (by decide +kernel)) holds18_40)

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_38 1691 2300) (Block.part data18_39 0 2885))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 1691 2300 (by decide +kernel)) (Block.ok.part holds18_39 0 2885 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_37 426 3564) (Block.part data18_38 0 1691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 426 3564 (by decide +kernel)) (Block.ok.part holds18_38 0 1691 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_35 3071 919) (Block.add data18_36 (Block.part data18_37 0 426)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 3071 919 (by decide +kernel)) (Block.ok.add holds18_36 (Block.ok.part holds18_37 0 426 (by decide +kernel))))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_34 1866 2125) (Block.part data18_35 0 3071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1866 2125 (by decide +kernel)) (Block.ok.part holds18_35 0 3071 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_33 673 3317) (Block.part data18_34 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 673 3317 (by decide +kernel)) (Block.ok.part holds18_34 0 1866 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_31 3652 338) (Block.add data18_32 (Block.part data18_33 0 673)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3652 338 (by decide +kernel)) (Block.ok.add holds18_32 (Block.ok.part holds18_33 0 673 (by decide +kernel))))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_30 2467 1524) (Block.part data18_31 0 3652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2467 1524 (by decide +kernel)) (Block.ok.part holds18_31 0 3652 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_29 1318 2672) (Block.part data18_30 0 2467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1318 2672 (by decide +kernel)) (Block.ok.part holds18_30 0 2467 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_28 217 3774) (Block.part data18_29 0 1318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 217 3774 (by decide +kernel)) (Block.ok.part holds18_29 0 1318 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_26 3127 863) (Block.add data18_27 (Block.part data18_28 0 217)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 3127 863 (by decide +kernel)) (Block.ok.add holds18_27 (Block.ok.part holds18_28 0 217 (by decide +kernel))))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_25 2151 1840) (Block.part data18_26 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 2151 1840 (by decide +kernel)) (Block.ok.part holds18_26 0 3127 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_24 1084 2906) (Block.part data18_25 0 2151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 1084 2906 (by decide +kernel)) (Block.ok.part holds18_25 0 2151 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 25 3966) (Block.part data18_24 0 1084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 25 3966 (by decide +kernel)) (Block.ok.part holds18_24 0 1084 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_21 2982 1009) (Block.add data18_22 (Block.part data18_23 0 25)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2982 1009 (by decide +kernel)) (Block.ok.add holds18_22 (Block.ok.part holds18_23 0 25 (by decide +kernel))))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_20 2204 1786) (Block.part data18_21 0 2982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2204 1786 (by decide +kernel)) (Block.ok.part holds18_21 0 2982 (by decide +kernel)))
