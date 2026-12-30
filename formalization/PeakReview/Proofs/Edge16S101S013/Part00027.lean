module

public import PeakReview.Proofs.Edge16S101S013.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,707 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_26 3971 35) (Block.part data8_27 0 3796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 3971 35 (by decide +kernel)) (Block.ok.part holds8_27 0 3796 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.part data8_26 4 3967)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_26 4 3967 (by decide +kernel))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_25 317 3690) (Block.part data8_26 0 4))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 317 3690 (by decide +kernel)) (Block.ok.part holds8_26 0 4 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_24 902 3104) (Block.part data8_25 0 317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 902 3104 (by decide +kernel)) (Block.ok.part holds8_25 0 317 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_23 1417 2589) (Block.part data8_24 0 902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 1417 2589 (by decide +kernel)) (Block.ok.part holds8_24 0 902 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_22 1931 2075) (Block.part data8_23 0 1417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 1931 2075 (by decide +kernel)) (Block.ok.part holds8_23 0 1417 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_21 2438 1569) (Block.part data8_22 0 1931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 2438 1569 (by decide +kernel)) (Block.ok.part holds8_22 0 1931 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_20 3086 920) (Block.part data8_21 0 2438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 3086 920 (by decide +kernel)) (Block.ok.part holds8_21 0 2438 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_19 3966 40) (Block.part data8_20 0 3086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 3966 40 (by decide +kernel)) (Block.ok.part holds8_20 0 3086 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.part data8_19 984 2982)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_19 984 2982 (by decide +kernel))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_18 1750 2256) (Block.part data8_19 0 984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 1750 2256 (by decide +kernel)) (Block.ok.part holds8_19 0 984 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_17 2439 1567) (Block.part data8_18 0 1750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2439 1567 (by decide +kernel)) (Block.ok.part holds8_18 0 1750 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_16 2814 1193) (Block.part data8_17 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 2814 1193 (by decide +kernel)) (Block.ok.part holds8_17 0 2439 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_15 3292 714) (Block.part data8_16 0 2814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 3292 714 (by decide +kernel)) (Block.ok.part holds8_16 0 2814 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_14 3797 209) (Block.part data8_15 0 3292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 3797 209 (by decide +kernel)) (Block.ok.part holds8_15 0 3292 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_14 333 3464)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_14 333 3464 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_13 824 3182) (Block.part data8_14 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 824 3182 (by decide +kernel)) (Block.ok.part holds8_14 0 333 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_12 1172 2835) (Block.part data8_13 0 824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1172 2835 (by decide +kernel)) (Block.ok.part holds8_13 0 824 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_11 1464 2542) (Block.part data8_12 0 1172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1464 2542 (by decide +kernel)) (Block.ok.part holds8_12 0 1172 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_10 1933 2073) (Block.part data8_11 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 1933 2073 (by decide +kernel)) (Block.ok.part holds8_11 0 1464 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_9 2400 1606) (Block.part data8_10 0 1933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2400 1606 (by decide +kernel)) (Block.ok.part holds8_10 0 1933 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_8 2875 1132) (Block.part data8_9 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2875 1132 (by decide +kernel)) (Block.ok.part holds8_9 0 2400 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_7 3262 744) (Block.part data8_8 0 2875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3262 744 (by decide +kernel)) (Block.ok.part holds8_8 0 2875 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_6 3669 337) (Block.part data8_7 0 3262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3669 337 (by decide +kernel)) (Block.ok.part holds8_7 0 3262 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_6 71 3598)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 71 3598 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 676 3330) (Block.part data8_6 0 71))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 676 3330 (by decide +kernel)) (Block.ok.part holds8_6 0 71 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 1359 2648) (Block.part data8_5 0 676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1359 2648 (by decide +kernel)) (Block.ok.part holds8_5 0 676 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 2082 1924) (Block.part data8_4 0 1359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2082 1924 (by decide +kernel)) (Block.ok.part holds8_4 0 1359 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2548 1458) (Block.part data8_3 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2548 1458 (by decide +kernel)) (Block.ok.part holds8_3 0 2082 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2986 1020) (Block.part data8_2 0 2548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2986 1020 (by decide +kernel)) (Block.ok.part holds8_2 0 2548 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3384 622) (Block.part data8_1 0 2986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3384 622 (by decide +kernel)) (Block.ok.part holds8_1 0 2986 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3384)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3384 (by decide +kernel))

theorem holds6_38 : Block.ok 16 data6_38 :=
  Block.pass (b := (Block.add (Block.part data7_40 3147 857) data7_41)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_40 3147 857 (by decide +kernel)) holds7_41)

theorem holds6_37 : Block.ok 16 data6_37 :=
  Block.pass (b := (Block.add (Block.part data7_39 2313 1691) (Block.part data7_40 0 3147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_39 2313 1691 (by decide +kernel)) (Block.ok.part holds7_40 0 3147 (by decide +kernel)))

theorem holds6_36 : Block.ok 16 data6_36 :=
  Block.pass (b := (Block.add (Block.part data7_38 1500 2503) (Block.part data7_39 0 2313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_38 1500 2503 (by decide +kernel)) (Block.ok.part holds7_39 0 2313 (by decide +kernel)))

theorem holds6_35 : Block.ok 16 data6_35 :=
  Block.pass (b := (Block.add (Block.part data7_37 710 3294) (Block.part data7_38 0 1500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_37 710 3294 (by decide +kernel)) (Block.ok.part holds7_38 0 1500 (by decide +kernel)))

theorem holds6_34 : Block.ok 16 data6_34 :=
  Block.pass (b := (Block.add (Block.part data7_35 3997 6) (Block.add data7_36 (Block.part data7_37 0 710)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_35 3997 6 (by decide +kernel)) (Block.ok.add holds7_36 (Block.ok.part holds7_37 0 710 (by decide +kernel))))

theorem holds6_33 : Block.ok 16 data6_33 :=
  Block.pass (b := (Block.add (Block.part data7_34 3379 625) (Block.part data7_35 0 3997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_34 3379 625 (by decide +kernel)) (Block.ok.part holds7_35 0 3997 (by decide +kernel)))

theorem holds6_32 : Block.ok 16 data6_32 :=
  Block.pass (b := (Block.add (Block.part data7_33 2686 1318) (Block.part data7_34 0 3379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_33 2686 1318 (by decide +kernel)) (Block.ok.part holds7_34 0 3379 (by decide +kernel)))

theorem holds6_31 : Block.ok 16 data6_31 :=
  Block.pass (b := (Block.add (Block.part data7_32 1995 2008) (Block.part data7_33 0 2686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_32 1995 2008 (by decide +kernel)) (Block.ok.part holds7_33 0 2686 (by decide +kernel)))

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_31 1278 2726) (Block.part data7_32 0 1995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 1278 2726 (by decide +kernel)) (Block.ok.part holds7_32 0 1995 (by decide +kernel)))

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_30 674 3330) (Block.part data7_31 0 1278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_30 674 3330 (by decide +kernel)) (Block.ok.part holds7_31 0 1278 (by decide +kernel)))
