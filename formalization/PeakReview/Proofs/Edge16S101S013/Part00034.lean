module

public import PeakReview.Proofs.Edge16S101S013.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,348 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_29 165 3838) (Block.part data7_30 0 674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_29 165 3838 (by decide +kernel)) (Block.ok.part holds7_30 0 674 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_27 3680 324) (Block.add data7_28 (Block.part data7_29 0 165)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 3680 324 (by decide +kernel)) (Block.ok.add holds7_28 (Block.ok.part holds7_29 0 165 (by decide +kernel))))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_26 3268 736) (Block.part data7_27 0 3680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 3268 736 (by decide +kernel)) (Block.ok.part holds7_27 0 3680 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_25 3049 954) (Block.part data7_26 0 3268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 3049 954 (by decide +kernel)) (Block.ok.part holds7_26 0 3268 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_24 2791 1213) (Block.part data7_25 0 3049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 2791 1213 (by decide +kernel)) (Block.ok.part holds7_25 0 3049 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_23 2719 1285) (Block.part data7_24 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 2719 1285 (by decide +kernel)) (Block.ok.part holds7_24 0 2791 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_22 2755 1248) (Block.part data7_23 0 2719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 2755 1248 (by decide +kernel)) (Block.ok.part holds7_23 0 2719 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_21 2940 1064) (Block.part data7_22 0 2755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 2940 1064 (by decide +kernel)) (Block.ok.part holds7_22 0 2755 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_20 2958 1046) (Block.part data7_21 0 2940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 2958 1046 (by decide +kernel)) (Block.ok.part holds7_21 0 2940 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_19 2771 1232) (Block.part data7_20 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 2771 1232 (by decide +kernel)) (Block.ok.part holds7_20 0 2958 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_18 2504 1500) (Block.part data7_19 0 2771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 2504 1500 (by decide +kernel)) (Block.ok.part holds7_19 0 2771 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_17 2405 1599) (Block.part data7_18 0 2504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 2405 1599 (by decide +kernel)) (Block.ok.part holds7_18 0 2504 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_16 2293 1710) (Block.part data7_17 0 2405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 2293 1710 (by decide +kernel)) (Block.ok.part holds7_17 0 2405 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_15 2055 1949) (Block.part data7_16 0 2293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2055 1949 (by decide +kernel)) (Block.ok.part holds7_16 0 2293 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_14 1883 2121) (Block.part data7_15 0 2055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 1883 2121 (by decide +kernel)) (Block.ok.part holds7_15 0 2055 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_13 1752 2252) (Block.part data7_14 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1752 2252 (by decide +kernel)) (Block.ok.part holds7_14 0 1883 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_12 1512 2491) (Block.part data7_13 0 1752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1512 2491 (by decide +kernel)) (Block.ok.part holds7_13 0 1752 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_11 1328 2676) (Block.part data7_12 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1328 2676 (by decide +kernel)) (Block.ok.part holds7_12 0 1512 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_10 1227 2777) (Block.part data7_11 0 1328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 1227 2777 (by decide +kernel)) (Block.ok.part holds7_11 0 1328 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_9 1238 2765) (Block.part data7_10 0 1227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 1238 2765 (by decide +kernel)) (Block.ok.part holds7_10 0 1227 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 1190 2814) (Block.part data7_9 0 1238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 1190 2814 (by decide +kernel)) (Block.ok.part holds7_9 0 1238 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 1027 2977) (Block.part data7_8 0 1190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1027 2977 (by decide +kernel)) (Block.ok.part holds7_8 0 1190 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 980 3023) (Block.part data7_7 0 1027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 980 3023 (by decide +kernel)) (Block.ok.part holds7_7 0 1027 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 922 3082) (Block.part data7_6 0 980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 922 3082 (by decide +kernel)) (Block.ok.part holds7_6 0 980 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 957 3047) (Block.part data7_5 0 922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 957 3047 (by decide +kernel)) (Block.ok.part holds7_5 0 922 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 828 3175) (Block.part data7_4 0 957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 828 3175 (by decide +kernel)) (Block.ok.part holds7_4 0 957 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 494 3510) (Block.part data7_3 0 828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 494 3510 (by decide +kernel)) (Block.ok.part holds7_3 0 828 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 173 3831) (Block.part data7_2 0 494))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 173 3831 (by decide +kernel)) (Block.ok.part holds7_2 0 494 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 173 (by decide +kernel)))

theorem holds5_32 : Block.ok 16 data5_32 :=
  Block.pass (b := (Block.add (Block.part data6_37 2886 1073) data6_38)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_37 2886 1073 (by decide +kernel)) holds6_38)

theorem holds5_31 : Block.ok 16 data5_31 :=
  Block.pass (b := (Block.add (Block.part data6_36 1775 2184) (Block.part data6_37 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_36 1775 2184 (by decide +kernel)) (Block.ok.part holds6_37 0 2886 (by decide +kernel)))

theorem holds5_30 : Block.ok 16 data5_30 :=
  Block.pass (b := (Block.add (Block.part data6_35 581 3378) (Block.part data6_36 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_35 581 3378 (by decide +kernel)) (Block.ok.part holds6_36 0 1775 (by decide +kernel)))

theorem holds5_29 : Block.ok 16 data5_29 :=
  Block.pass (b := (Block.add (Block.part data6_33 3401 558) (Block.add data6_34 (Block.part data6_35 0 581)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_33 3401 558 (by decide +kernel)) (Block.ok.add holds6_34 (Block.ok.part holds6_35 0 581 (by decide +kernel))))

theorem holds5_28 : Block.ok 16 data5_28 :=
  Block.pass (b := (Block.add (Block.part data6_32 2506 1453) (Block.part data6_33 0 3401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_32 2506 1453 (by decide +kernel)) (Block.ok.part holds6_33 0 3401 (by decide +kernel)))

theorem holds5_27 : Block.ok 16 data5_27 :=
  Block.pass (b := (Block.add (Block.part data6_31 1545 2414) (Block.part data6_32 0 2506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_31 1545 2414 (by decide +kernel)) (Block.ok.part holds6_32 0 2506 (by decide +kernel)))

theorem holds5_26 : Block.ok 16 data5_26 :=
  Block.pass (b := (Block.add (Block.part data6_30 606 3353) (Block.part data6_31 0 1545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_30 606 3353 (by decide +kernel)) (Block.ok.part holds6_31 0 1545 (by decide +kernel)))

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_28 3541 418) (Block.add data6_29 (Block.part data6_30 0 606)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 3541 418 (by decide +kernel)) (Block.ok.add holds6_29 (Block.ok.part holds6_30 0 606 (by decide +kernel))))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_27 2572 1387) (Block.part data6_28 0 3541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 2572 1387 (by decide +kernel)) (Block.ok.part holds6_28 0 3541 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_26 1818 2141) (Block.part data6_27 0 2572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 1818 2141 (by decide +kernel)) (Block.ok.part holds6_27 0 2572 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_25 1135 2824) (Block.part data6_26 0 1818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 1135 2824 (by decide +kernel)) (Block.ok.part holds6_26 0 1818 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_24 555 3404) (Block.part data6_25 0 1135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 555 3404 (by decide +kernel)) (Block.ok.part holds6_25 0 1135 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_23 30 3929) (Block.part data6_24 0 555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 30 3929 (by decide +kernel)) (Block.ok.part holds6_24 0 555 (by decide +kernel)))
