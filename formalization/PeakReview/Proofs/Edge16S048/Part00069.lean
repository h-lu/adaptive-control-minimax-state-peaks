module

public import PeakReview.Proofs.Edge16S048.Part00062

/-! Terminal root 16. The kernel checks every transition on 168,079 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_34 761 3256) (Block.part data19_35 0 1247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 761 3256 (by decide +kernel)) (Block.ok.part holds19_35 0 1247 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_33 183 3833) (Block.part data19_34 0 761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 183 3833 (by decide +kernel)) (Block.ok.part holds19_34 0 761 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_31 3515 501) (Block.add data19_32 (Block.part data19_33 0 183)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3515 501 (by decide +kernel)) (Block.ok.add holds19_32 (Block.ok.part holds19_33 0 183 (by decide +kernel))))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_30 2873 1143) (Block.part data19_31 0 3515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2873 1143 (by decide +kernel)) (Block.ok.part holds19_31 0 3515 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_29 2221 1796) (Block.part data19_30 0 2873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2221 1796 (by decide +kernel)) (Block.ok.part holds19_30 0 2873 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_28 1625 2391) (Block.part data19_29 0 2221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1625 2391 (by decide +kernel)) (Block.ok.part holds19_29 0 2221 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_27 1098 2919) (Block.part data19_28 0 1625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1098 2919 (by decide +kernel)) (Block.ok.part holds19_28 0 1625 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_26 502 3514) (Block.part data19_27 0 1098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 502 3514 (by decide +kernel)) (Block.ok.part holds19_27 0 1098 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_24 3782 234) (Block.add data19_25 (Block.part data19_26 0 502)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3782 234 (by decide +kernel)) (Block.ok.add holds19_25 (Block.ok.part holds19_26 0 502 (by decide +kernel))))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_23 3074 943) (Block.part data19_24 0 3782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3074 943 (by decide +kernel)) (Block.ok.part holds19_24 0 3782 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_22 2468 1548) (Block.part data19_23 0 3074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 2468 1548 (by decide +kernel)) (Block.ok.part holds19_23 0 3074 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_21 1847 2170) (Block.part data19_22 0 2468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1847 2170 (by decide +kernel)) (Block.ok.part holds19_22 0 2468 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_20 1246 2770) (Block.part data19_21 0 1847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1246 2770 (by decide +kernel)) (Block.ok.part holds19_21 0 1847 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_19 622 3395) (Block.part data19_20 0 1246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 622 3395 (by decide +kernel)) (Block.ok.part holds19_20 0 1246 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_18 4 4012) (Block.part data19_19 0 622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 4 4012 (by decide +kernel)) (Block.ok.part holds19_19 0 622 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_16 3424 592) (Block.add data19_17 (Block.part data19_18 0 4)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 3424 592 (by decide +kernel)) (Block.ok.add holds19_17 (Block.ok.part holds19_18 0 4 (by decide +kernel))))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_15 2829 1187) (Block.part data19_16 0 3424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2829 1187 (by decide +kernel)) (Block.ok.part holds19_16 0 3424 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_14 2189 1828) (Block.part data19_15 0 2829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2189 1828 (by decide +kernel)) (Block.ok.part holds19_15 0 2829 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_13 1411 2605) (Block.part data19_14 0 2189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1411 2605 (by decide +kernel)) (Block.ok.part holds19_14 0 2189 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_12 464 3553) (Block.part data19_13 0 1411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 464 3553 (by decide +kernel)) (Block.ok.part holds19_13 0 1411 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 3565 452) (Block.add data19_11 (Block.part data19_12 0 464)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3565 452 (by decide +kernel)) (Block.ok.add holds19_11 (Block.ok.part holds19_12 0 464 (by decide +kernel))))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 2876 1140) (Block.part data19_10 0 3565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2876 1140 (by decide +kernel)) (Block.ok.part holds19_10 0 3565 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 2100 1917) (Block.part data19_9 0 2876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2100 1917 (by decide +kernel)) (Block.ok.part holds19_9 0 2876 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_7 1312 2704) (Block.part data19_8 0 2100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1312 2704 (by decide +kernel)) (Block.ok.part holds19_8 0 2100 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_6 430 3587) (Block.part data19_7 0 1312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 430 3587 (by decide +kernel)) (Block.ok.part holds19_7 0 1312 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 3547 470) (Block.add data19_5 (Block.part data19_6 0 430)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3547 470 (by decide +kernel)) (Block.ok.add holds19_5 (Block.ok.part holds19_6 0 430 (by decide +kernel))))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 2558 1458) (Block.part data19_4 0 3547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 2558 1458 (by decide +kernel)) (Block.ok.part holds19_4 0 3547 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1634 2383) (Block.part data19_3 0 2558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1634 2383 (by decide +kernel)) (Block.ok.part holds19_3 0 2558 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 804 3212) (Block.part data19_2 0 1634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 804 3212 (by decide +kernel)) (Block.ok.part holds19_2 0 1634 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 804 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_39 3652 378) data18_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 3652 378 (by decide +kernel)) holds18_40)

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_38 3152 877) (Block.part data18_39 0 3652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 3152 877 (by decide +kernel)) (Block.ok.part holds18_39 0 3652 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_37 2642 1388) (Block.part data18_38 0 3152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 2642 1388 (by decide +kernel)) (Block.ok.part holds18_38 0 3152 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_36 2140 1889) (Block.part data18_37 0 2642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 2140 1889 (by decide +kernel)) (Block.ok.part holds18_37 0 2642 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_35 1483 2547) (Block.part data18_36 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1483 2547 (by decide +kernel)) (Block.ok.part holds18_36 0 2140 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_34 853 3176) (Block.part data18_35 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 853 3176 (by decide +kernel)) (Block.ok.part holds18_35 0 1483 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_33 50 3980) (Block.part data18_34 0 853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 50 3980 (by decide +kernel)) (Block.ok.part holds18_34 0 853 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_31 3252 778) (Block.add data18_32 (Block.part data18_33 0 50)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3252 778 (by decide +kernel)) (Block.ok.add holds18_32 (Block.ok.part holds18_33 0 50 (by decide +kernel))))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_30 2340 1689) (Block.part data18_31 0 3252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2340 1689 (by decide +kernel)) (Block.ok.part holds18_31 0 3252 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_29 1512 2518) (Block.part data18_30 0 2340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1512 2518 (by decide +kernel)) (Block.ok.part holds18_30 0 2340 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_28 552 3477) (Block.part data18_29 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 552 3477 (by decide +kernel)) (Block.ok.part holds18_29 0 1512 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_26 3545 485) (Block.add data18_27 (Block.part data18_28 0 552)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 3545 485 (by decide +kernel)) (Block.ok.add holds18_27 (Block.ok.part holds18_28 0 552 (by decide +kernel))))
