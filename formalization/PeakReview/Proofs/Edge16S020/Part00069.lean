module

public import PeakReview.Proofs.Edge16S020.Part00062

/-! Terminal root 16. The kernel checks every transition on 167,728 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_42 420 3592) (Block.part data18_43 0 1698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 420 3592 (by decide +kernel)) (Block.ok.part holds18_43 0 1698 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_40 3202 810) (Block.add data18_41 (Block.part data18_42 0 420)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_40 3202 810 (by decide +kernel)) (Block.ok.add holds18_41 (Block.ok.part holds18_42 0 420 (by decide +kernel))))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_39 1926 2086) (Block.part data18_40 0 3202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 1926 2086 (by decide +kernel)) (Block.ok.part holds18_40 0 3202 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_38 658 3355) (Block.part data18_39 0 1926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 658 3355 (by decide +kernel)) (Block.ok.part holds18_39 0 1926 (by decide +kernel)))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_36 3411 601) (Block.add data18_37 (Block.part data18_38 0 658)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 3411 601 (by decide +kernel)) (Block.ok.add holds18_37 (Block.ok.part holds18_38 0 658 (by decide +kernel))))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_35 2072 1940) (Block.part data18_36 0 3411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 2072 1940 (by decide +kernel)) (Block.ok.part holds18_36 0 3411 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_34 856 3156) (Block.part data18_35 0 2072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 856 3156 (by decide +kernel)) (Block.ok.part holds18_35 0 2072 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_32 3827 186) (Block.add data18_33 (Block.part data18_34 0 856)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 3827 186 (by decide +kernel)) (Block.ok.add holds18_33 (Block.ok.part holds18_34 0 856 (by decide +kernel))))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_31 2562 1450) (Block.part data18_32 0 3827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 2562 1450 (by decide +kernel)) (Block.ok.part holds18_32 0 3827 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_30 1423 2589) (Block.part data18_31 0 2562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 1423 2589 (by decide +kernel)) (Block.ok.part holds18_31 0 2562 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_29 237 3775) (Block.part data18_30 0 1423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 237 3775 (by decide +kernel)) (Block.ok.part holds18_30 0 1423 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_27 3193 819) (Block.add data18_28 (Block.part data18_29 0 237)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3193 819 (by decide +kernel)) (Block.ok.add holds18_28 (Block.ok.part holds18_29 0 237 (by decide +kernel))))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_26 2084 1928) (Block.part data18_27 0 3193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2084 1928 (by decide +kernel)) (Block.ok.part holds18_27 0 3193 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_25 798 3215) (Block.part data18_26 0 2084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 798 3215 (by decide +kernel)) (Block.ok.part holds18_26 0 2084 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_23 3912 100) (Block.add data18_24 (Block.part data18_25 0 798)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3912 100 (by decide +kernel)) (Block.ok.add holds18_24 (Block.ok.part holds18_25 0 798 (by decide +kernel))))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_22 2797 1215) (Block.part data18_23 0 3912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2797 1215 (by decide +kernel)) (Block.ok.part holds18_23 0 3912 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_21 1720 2292) (Block.part data18_22 0 2797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1720 2292 (by decide +kernel)) (Block.ok.part holds18_22 0 2797 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_20 675 3337) (Block.part data18_21 0 1720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 675 3337 (by decide +kernel)) (Block.ok.part holds18_21 0 1720 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_18 3464 548) (Block.add data18_19 (Block.part data18_20 0 675)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3464 548 (by decide +kernel)) (Block.ok.add holds18_19 (Block.ok.part holds18_20 0 675 (by decide +kernel))))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_17 2376 1636) (Block.part data18_18 0 3464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2376 1636 (by decide +kernel)) (Block.ok.part holds18_18 0 3464 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_16 1432 2580) (Block.part data18_17 0 2376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1432 2580 (by decide +kernel)) (Block.ok.part holds18_17 0 2376 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_15 711 3301) (Block.part data18_16 0 1432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 711 3301 (by decide +kernel)) (Block.ok.part holds18_16 0 1432 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_13 3724 288) (Block.add data18_14 (Block.part data18_15 0 711)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3724 288 (by decide +kernel)) (Block.ok.add holds18_14 (Block.ok.part holds18_15 0 711 (by decide +kernel))))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_12 2860 1153) (Block.part data18_13 0 3724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2860 1153 (by decide +kernel)) (Block.ok.part holds18_13 0 3724 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_11 1935 2077) (Block.part data18_12 0 2860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1935 2077 (by decide +kernel)) (Block.ok.part holds18_12 0 2860 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 1086 2926) (Block.part data18_11 0 1935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1086 2926 (by decide +kernel)) (Block.ok.part holds18_11 0 1935 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 432 3580) (Block.part data18_10 0 1086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 432 3580 (by decide +kernel)) (Block.ok.part holds18_10 0 1086 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 3856 156) (Block.add data18_8 (Block.part data18_9 0 432)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 3856 156 (by decide +kernel)) (Block.ok.add holds18_8 (Block.ok.part holds18_9 0 432 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 3273 740) (Block.part data18_7 0 3856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3273 740 (by decide +kernel)) (Block.ok.part holds18_7 0 3856 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 2766 1246) (Block.part data18_6 0 3273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2766 1246 (by decide +kernel)) (Block.ok.part holds18_6 0 3273 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 2321 1691) (Block.part data18_5 0 2766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2321 1691 (by decide +kernel)) (Block.ok.part holds18_5 0 2766 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 1871 2141) (Block.part data18_4 0 2321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1871 2141 (by decide +kernel)) (Block.ok.part holds18_4 0 2321 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1329 2683) (Block.part data18_3 0 1871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1329 2683 (by decide +kernel)) (Block.ok.part holds18_3 0 1871 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 667 3345) (Block.part data18_2 0 1329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 667 3345 (by decide +kernel)) (Block.ok.part holds18_2 0 1329 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 667 (by decide +kernel)))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_44 2679 1310) data17_45)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 2679 1310 (by decide +kernel)) holds17_45)

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_43 1313 2676) (Block.part data17_44 0 2679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 1313 2676 (by decide +kernel)) (Block.ok.part holds17_44 0 2679 (by decide +kernel)))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_41 3869 120) (Block.add data17_42 (Block.part data17_43 0 1313)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 3869 120 (by decide +kernel)) (Block.ok.add holds17_42 (Block.ok.part holds17_43 0 1313 (by decide +kernel))))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_40 2404 1585) (Block.part data17_41 0 3869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 2404 1585 (by decide +kernel)) (Block.ok.part holds17_41 0 3869 (by decide +kernel)))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_39 804 3185) (Block.part data17_40 0 2404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 804 3185 (by decide +kernel)) (Block.ok.part holds17_40 0 2404 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_37 3329 660) (Block.add data17_38 (Block.part data17_39 0 804)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 3329 660 (by decide +kernel)) (Block.ok.add holds17_38 (Block.ok.part holds17_39 0 804 (by decide +kernel))))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_36 1630 2359) (Block.part data17_37 0 3329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 1630 2359 (by decide +kernel)) (Block.ok.part holds17_37 0 3329 (by decide +kernel)))
