module

public import PeakReview.Proofs.Press12.Part00216

/-! Terminal root 12. The kernel checks every transition on 169,408 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds29_33 : Block.ok 12 data29_33 :=
  Block.pass (b := (Block.add (Block.part data30_38 3793 252) (Block.add data30_39 (Block.part data30_40 0 594)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_38 3793 252 (by decide +kernel)) (Block.ok.add holds30_39 (Block.ok.part holds30_40 0 594 (by decide +kernel))))

theorem holds29_32 : Block.ok 12 data29_32 :=
  Block.pass (b := (Block.add (Block.part data30_37 2850 1196) (Block.part data30_38 0 3793))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_37 2850 1196 (by decide +kernel)) (Block.ok.part holds30_38 0 3793 (by decide +kernel)))

theorem holds29_31 : Block.ok 12 data29_31 :=
  Block.pass (b := (Block.add (Block.part data30_36 2036 2010) (Block.part data30_37 0 2850))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_36 2036 2010 (by decide +kernel)) (Block.ok.part holds30_37 0 2850 (by decide +kernel)))

theorem holds29_30 : Block.ok 12 data29_30 :=
  Block.pass (b := (Block.add (Block.part data30_35 1293 2752) (Block.part data30_36 0 2036))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_35 1293 2752 (by decide +kernel)) (Block.ok.part holds30_36 0 2036 (by decide +kernel)))

theorem holds29_29 : Block.ok 12 data29_29 :=
  Block.pass (b := (Block.add (Block.part data30_34 648 3398) (Block.part data30_35 0 1293))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_34 648 3398 (by decide +kernel)) (Block.ok.part holds30_35 0 1293 (by decide +kernel)))

theorem holds29_28 : Block.ok 12 data29_28 :=
  Block.pass (b := (Block.add (Block.part data30_32 3994 52) (Block.add data30_33 (Block.part data30_34 0 648)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_32 3994 52 (by decide +kernel)) (Block.ok.add holds30_33 (Block.ok.part holds30_34 0 648 (by decide +kernel))))

theorem holds29_27 : Block.ok 12 data29_27 :=
  Block.pass (b := (Block.add (Block.part data30_31 3216 830) (Block.part data30_32 0 3994))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_31 3216 830 (by decide +kernel)) (Block.ok.part holds30_32 0 3994 (by decide +kernel)))

theorem holds29_26 : Block.ok 12 data29_26 :=
  Block.pass (b := (Block.add (Block.part data30_30 2472 1573) (Block.part data30_31 0 3216))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_30 2472 1573 (by decide +kernel)) (Block.ok.part holds30_31 0 3216 (by decide +kernel)))

theorem holds29_25 : Block.ok 12 data29_25 :=
  Block.pass (b := (Block.add (Block.part data30_29 1655 2391) (Block.part data30_30 0 2472))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_29 1655 2391 (by decide +kernel)) (Block.ok.part holds30_30 0 2472 (by decide +kernel)))

theorem holds29_24 : Block.ok 12 data29_24 :=
  Block.pass (b := (Block.add (Block.part data30_28 846 3200) (Block.part data30_29 0 1655))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_28 846 3200 (by decide +kernel)) (Block.ok.part holds30_29 0 1655 (by decide +kernel)))

theorem holds29_23 : Block.ok 12 data29_23 :=
  Block.pass (b := (Block.add (Block.part data30_27 118 3927) (Block.part data30_28 0 846))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_27 118 3927 (by decide +kernel)) (Block.ok.part holds30_28 0 846 (by decide +kernel)))

theorem holds29_22 : Block.ok 12 data29_22 :=
  Block.pass (b := (Block.add (Block.part data30_25 3565 480) (Block.add data30_26 (Block.part data30_27 0 118)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_25 3565 480 (by decide +kernel)) (Block.ok.add holds30_26 (Block.ok.part holds30_27 0 118 (by decide +kernel))))

theorem holds29_21 : Block.ok 12 data29_21 :=
  Block.pass (b := (Block.add (Block.part data30_24 2917 1129) (Block.part data30_25 0 3565))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_24 2917 1129 (by decide +kernel)) (Block.ok.part holds30_25 0 3565 (by decide +kernel)))

theorem holds29_20 : Block.ok 12 data29_20 :=
  Block.pass (b := (Block.add (Block.part data30_23 2143 1903) (Block.part data30_24 0 2917))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_23 2143 1903 (by decide +kernel)) (Block.ok.part holds30_24 0 2917 (by decide +kernel)))

theorem holds29_19 : Block.ok 12 data29_19 :=
  Block.pass (b := (Block.add (Block.part data30_22 1279 2766) (Block.part data30_23 0 2143))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_22 1279 2766 (by decide +kernel)) (Block.ok.part holds30_23 0 2143 (by decide +kernel)))

theorem holds29_18 : Block.ok 12 data29_18 :=
  Block.pass (b := (Block.add (Block.part data30_21 383 3663) (Block.part data30_22 0 1279))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_21 383 3663 (by decide +kernel)) (Block.ok.part holds30_22 0 1279 (by decide +kernel)))

theorem holds29_17 : Block.ok 12 data29_17 :=
  Block.pass (b := (Block.add (Block.part data30_19 3593 453) (Block.add data30_20 (Block.part data30_21 0 383)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_19 3593 453 (by decide +kernel)) (Block.ok.add holds30_20 (Block.ok.part holds30_21 0 383 (by decide +kernel))))

theorem holds29_16 : Block.ok 12 data29_16 :=
  Block.pass (b := (Block.add (Block.part data30_18 2799 1247) (Block.part data30_19 0 3593))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_18 2799 1247 (by decide +kernel)) (Block.ok.part holds30_19 0 3593 (by decide +kernel)))

theorem holds29_15 : Block.ok 12 data29_15 :=
  Block.pass (b := (Block.add (Block.part data30_17 1905 2140) (Block.part data30_18 0 2799))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_17 1905 2140 (by decide +kernel)) (Block.ok.part holds30_18 0 2799 (by decide +kernel)))

theorem holds29_14 : Block.ok 12 data29_14 :=
  Block.pass (b := (Block.add (Block.part data30_16 951 3095) (Block.part data30_17 0 1905))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_16 951 3095 (by decide +kernel)) (Block.ok.part holds30_17 0 1905 (by decide +kernel)))

theorem holds29_13 : Block.ok 12 data29_13 :=
  Block.pass (b := (Block.add (Block.part data30_14 4035 11) (Block.add data30_15 (Block.part data30_16 0 951)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_14 4035 11 (by decide +kernel)) (Block.ok.add holds30_15 (Block.ok.part holds30_16 0 951 (by decide +kernel))))

theorem holds29_12 : Block.ok 12 data29_12 :=
  Block.pass (b := (Block.add (Block.part data30_13 3175 871) (Block.part data30_14 0 4035))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_13 3175 871 (by decide +kernel)) (Block.ok.part holds30_14 0 4035 (by decide +kernel)))

theorem holds29_11 : Block.ok 12 data29_11 :=
  Block.pass (b := (Block.add (Block.part data30_12 2361 1684) (Block.part data30_13 0 3175))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_12 2361 1684 (by decide +kernel)) (Block.ok.part holds30_13 0 3175 (by decide +kernel)))

theorem holds29_10 : Block.ok 12 data29_10 :=
  Block.pass (b := (Block.add (Block.part data30_11 1620 2426) (Block.part data30_12 0 2361))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_11 1620 2426 (by decide +kernel)) (Block.ok.part holds30_12 0 2361 (by decide +kernel)))

theorem holds29_9 : Block.ok 12 data29_9 :=
  Block.pass (b := (Block.add (Block.part data30_10 1013 3032) (Block.part data30_11 0 1620))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_10 1013 3032 (by decide +kernel)) (Block.ok.part holds30_11 0 1620 (by decide +kernel)))

theorem holds29_8 : Block.ok 12 data29_8 :=
  Block.pass (b := (Block.add (Block.part data30_9 290 3756) (Block.part data30_10 0 1013))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_9 290 3756 (by decide +kernel)) (Block.ok.part holds30_10 0 1013 (by decide +kernel)))

theorem holds29_7 : Block.ok 12 data29_7 :=
  Block.pass (b := (Block.add (Block.part data30_7 3663 382) (Block.add data30_8 (Block.part data30_9 0 290)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_7 3663 382 (by decide +kernel)) (Block.ok.add holds30_8 (Block.ok.part holds30_9 0 290 (by decide +kernel))))

theorem holds29_6 : Block.ok 12 data29_6 :=
  Block.pass (b := (Block.add (Block.part data30_6 3028 1018) (Block.part data30_7 0 3663))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_6 3028 1018 (by decide +kernel)) (Block.ok.part holds30_7 0 3663 (by decide +kernel)))

theorem holds29_5 : Block.ok 12 data29_5 :=
  Block.pass (b := (Block.add (Block.part data30_5 2506 1539) (Block.part data30_6 0 3028))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_5 2506 1539 (by decide +kernel)) (Block.ok.part holds30_6 0 3028 (by decide +kernel)))

theorem holds29_4 : Block.ok 12 data29_4 :=
  Block.pass (b := (Block.add (Block.part data30_4 1797 2249) (Block.part data30_5 0 2506))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_4 1797 2249 (by decide +kernel)) (Block.ok.part holds30_5 0 2506 (by decide +kernel)))

theorem holds29_3 : Block.ok 12 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_3 1164 2882) (Block.part data30_4 0 1797))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_3 1164 2882 (by decide +kernel)) (Block.ok.part holds30_4 0 1797 (by decide +kernel)))

theorem holds29_2 : Block.ok 12 data29_2 :=
  Block.pass (b := (Block.add (Block.part data30_2 774 3271) (Block.part data30_3 0 1164))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_2 774 3271 (by decide +kernel)) (Block.ok.part holds30_3 0 1164 (by decide +kernel)))

theorem holds29_1 : Block.ok 12 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_1 429 3617) (Block.part data30_2 0 774))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 429 3617 (by decide +kernel)) (Block.ok.part holds30_2 0 774 (by decide +kernel)))

theorem holds29_0 : Block.ok 12 data29_0 :=
  Block.pass (b := (Block.add data30_0 (Block.part data30_1 0 429))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds30_0 (Block.ok.part holds30_1 0 429 (by decide +kernel)))

theorem holds28_39 : Block.ok 12 data28_39 :=
  Block.pass (b := (Block.add (Block.part data29_49 3132 891) data29_50)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_49 3132 891 (by decide +kernel)) holds29_50)

theorem holds28_38 : Block.ok 12 data28_38 :=
  Block.pass (b := (Block.add (Block.part data29_48 2136 1887) (Block.part data29_49 0 3132))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_48 2136 1887 (by decide +kernel)) (Block.ok.part holds29_49 0 3132 (by decide +kernel)))

theorem holds28_37 : Block.ok 12 data28_37 :=
  Block.pass (b := (Block.add (Block.part data29_47 1098 2926) (Block.part data29_48 0 2136))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_47 1098 2926 (by decide +kernel)) (Block.ok.part holds29_48 0 2136 (by decide +kernel)))

theorem holds28_36 : Block.ok 12 data28_36 :=
  Block.pass (b := (Block.add (Block.part data29_45 4019 4) (Block.add data29_46 (Block.part data29_47 0 1098)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_45 4019 4 (by decide +kernel)) (Block.ok.add holds29_46 (Block.ok.part holds29_47 0 1098 (by decide +kernel))))

theorem holds28_35 : Block.ok 12 data28_35 :=
  Block.pass (b := (Block.add (Block.part data29_44 2851 1172) (Block.part data29_45 0 4019))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_44 2851 1172 (by decide +kernel)) (Block.ok.part holds29_45 0 4019 (by decide +kernel)))

theorem holds28_34 : Block.ok 12 data28_34 :=
  Block.pass (b := (Block.add (Block.part data29_43 1641 2383) (Block.part data29_44 0 2851))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_43 1641 2383 (by decide +kernel)) (Block.ok.part holds29_44 0 2851 (by decide +kernel)))

theorem holds28_33 : Block.ok 12 data28_33 :=
  Block.pass (b := (Block.add (Block.part data29_42 425 3598) (Block.part data29_43 0 1641))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_42 425 3598 (by decide +kernel)) (Block.ok.part holds29_43 0 1641 (by decide +kernel)))

theorem holds28_32 : Block.ok 12 data28_32 :=
  Block.pass (b := (Block.add (Block.part data29_40 3161 863) (Block.add data29_41 (Block.part data29_42 0 425)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_40 3161 863 (by decide +kernel)) (Block.ok.add holds29_41 (Block.ok.part holds29_42 0 425 (by decide +kernel))))
