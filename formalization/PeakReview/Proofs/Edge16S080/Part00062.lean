module

public import PeakReview.Proofs.Edge16S080.Part00055

/-! Terminal root 16. The kernel checks every transition on 166,519 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_36 3320 698) (Block.part data19_37 0 3995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 3320 698 (by decide +kernel)) (Block.ok.part holds19_37 0 3995 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_35 2553 1465) (Block.part data19_36 0 3320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 2553 1465 (by decide +kernel)) (Block.ok.part holds19_36 0 3320 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_34 1869 2149) (Block.part data19_35 0 2553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 1869 2149 (by decide +kernel)) (Block.ok.part holds19_35 0 2553 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_33 1072 2946) (Block.part data19_34 0 1869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 1072 2946 (by decide +kernel)) (Block.ok.part holds19_34 0 1869 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_32 405 3613) (Block.part data19_33 0 1072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 405 3613 (by decide +kernel)) (Block.ok.part holds19_33 0 1072 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_30 3600 418) (Block.add data19_31 (Block.part data19_32 0 405)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 3600 418 (by decide +kernel)) (Block.ok.add holds19_31 (Block.ok.part holds19_32 0 405 (by decide +kernel))))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_29 2865 1153) (Block.part data19_30 0 3600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2865 1153 (by decide +kernel)) (Block.ok.part holds19_30 0 3600 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_28 2161 1857) (Block.part data19_29 0 2865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 2161 1857 (by decide +kernel)) (Block.ok.part holds19_29 0 2865 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_27 1544 2474) (Block.part data19_28 0 2161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1544 2474 (by decide +kernel)) (Block.ok.part holds19_28 0 2161 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_26 894 3124) (Block.part data19_27 0 1544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 894 3124 (by decide +kernel)) (Block.ok.part holds19_27 0 1544 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_25 248 3770) (Block.part data19_26 0 894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 248 3770 (by decide +kernel)) (Block.ok.part holds19_26 0 894 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_23 3603 415) (Block.add data19_24 (Block.part data19_25 0 248)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3603 415 (by decide +kernel)) (Block.ok.add holds19_24 (Block.ok.part holds19_25 0 248 (by decide +kernel))))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_22 3003 1015) (Block.part data19_23 0 3603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3003 1015 (by decide +kernel)) (Block.ok.part holds19_23 0 3603 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 2429 1589) (Block.part data19_22 0 3003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2429 1589 (by decide +kernel)) (Block.ok.part holds19_22 0 3003 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_20 1878 2140) (Block.part data19_21 0 2429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1878 2140 (by decide +kernel)) (Block.ok.part holds19_21 0 2429 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_19 1193 2825) (Block.part data19_20 0 1878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1193 2825 (by decide +kernel)) (Block.ok.part holds19_20 0 1878 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_18 420 3598) (Block.part data19_19 0 1193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 420 3598 (by decide +kernel)) (Block.ok.part holds19_19 0 1193 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_16 3838 180) (Block.add data19_17 (Block.part data19_18 0 420)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 3838 180 (by decide +kernel)) (Block.ok.add holds19_17 (Block.ok.part holds19_18 0 420 (by decide +kernel))))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_15 3154 864) (Block.part data19_16 0 3838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3154 864 (by decide +kernel)) (Block.ok.part holds19_16 0 3838 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_14 2558 1460) (Block.part data19_15 0 3154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2558 1460 (by decide +kernel)) (Block.ok.part holds19_15 0 3154 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 1849 2169) (Block.part data19_14 0 2558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1849 2169 (by decide +kernel)) (Block.ok.part holds19_14 0 2558 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 1243 2775) (Block.part data19_13 0 1849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1243 2775 (by decide +kernel)) (Block.ok.part holds19_13 0 1849 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 693 3325) (Block.part data19_12 0 1243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 693 3325 (by decide +kernel)) (Block.ok.part holds19_12 0 1243 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 163 3855) (Block.part data19_11 0 693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 163 3855 (by decide +kernel)) (Block.ok.part holds19_11 0 693 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 3677 341) (Block.add data19_9 (Block.part data19_10 0 163)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3677 341 (by decide +kernel)) (Block.ok.add holds19_9 (Block.ok.part holds19_10 0 163 (by decide +kernel))))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 3153 865) (Block.part data19_8 0 3677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3153 865 (by decide +kernel)) (Block.ok.part holds19_8 0 3677 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 2689 1329) (Block.part data19_7 0 3153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2689 1329 (by decide +kernel)) (Block.ok.part holds19_7 0 3153 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 2194 1824) (Block.part data19_6 0 2689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2194 1824 (by decide +kernel)) (Block.ok.part holds19_6 0 2689 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 1730 2288) (Block.part data19_5 0 2194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 1730 2288 (by decide +kernel)) (Block.ok.part holds19_5 0 2194 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1210 2808) (Block.part data19_4 0 1730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1210 2808 (by decide +kernel)) (Block.ok.part holds19_4 0 1730 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 803 3215) (Block.part data19_3 0 1210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 803 3215 (by decide +kernel)) (Block.ok.part holds19_3 0 1210 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 381 3637) (Block.part data19_2 0 803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 381 3637 (by decide +kernel)) (Block.ok.part holds19_2 0 803 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 381 (by decide +kernel)))

theorem holds17_40 : Block.ok 16 data17_40 :=
  Block.pass (b := (Block.add (Block.part data18_53 2723 1240) data18_54)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_53 2723 1240 (by decide +kernel)) holds18_54)

theorem holds17_39 : Block.ok 16 data17_39 :=
  Block.pass (b := (Block.add (Block.part data18_52 1375 2589) (Block.part data18_53 0 2723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_52 1375 2589 (by decide +kernel)) (Block.ok.part holds18_53 0 2723 (by decide +kernel)))

theorem holds17_38 : Block.ok 16 data17_38 :=
  Block.pass (b := (Block.add (Block.part data18_51 82 3881) (Block.part data18_52 0 1375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_51 82 3881 (by decide +kernel)) (Block.ok.part holds18_52 0 1375 (by decide +kernel)))

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_49 2673 1290) (Block.add data18_50 (Block.part data18_51 0 82)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_49 2673 1290 (by decide +kernel)) (Block.ok.add holds18_50 (Block.ok.part holds18_51 0 82 (by decide +kernel))))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_48 1465 2498) (Block.part data18_49 0 2673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 1465 2498 (by decide +kernel)) (Block.ok.part holds18_49 0 2673 (by decide +kernel)))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_47 110 3854) (Block.part data18_48 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_47 110 3854 (by decide +kernel)) (Block.ok.part holds18_48 0 1465 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_45 2740 1224) (Block.add data18_46 (Block.part data18_47 0 110)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 2740 1224 (by decide +kernel)) (Block.ok.add holds18_46 (Block.ok.part holds18_47 0 110 (by decide +kernel))))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_44 1248 2715) (Block.part data18_45 0 2740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 1248 2715 (by decide +kernel)) (Block.ok.part holds18_45 0 2740 (by decide +kernel)))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_42 3689 274) (Block.add data18_43 (Block.part data18_44 0 1248)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 3689 274 (by decide +kernel)) (Block.ok.add holds18_43 (Block.ok.part holds18_44 0 1248 (by decide +kernel))))
