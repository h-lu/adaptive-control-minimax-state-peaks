module

public import PeakReview.Proofs.Edge20S010.Part00027

/-! Terminal root 20. The kernel checks every transition on 165,926 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_26 674 3292) (Block.part data19_27 0 626))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 674 3292 (by decide +kernel)) (Block.ok.part holds19_27 0 626 (by decide +kernel)))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_25 659 3307) (Block.part data19_26 0 674))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 659 3307 (by decide +kernel)) (Block.ok.part holds19_26 0 674 (by decide +kernel)))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_24 650 3316) (Block.part data19_25 0 659))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 650 3316 (by decide +kernel)) (Block.ok.part holds19_25 0 659 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_23 807 3159) (Block.part data19_24 0 650))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 807 3159 (by decide +kernel)) (Block.ok.part holds19_24 0 650 (by decide +kernel)))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_22 938 3027) (Block.part data19_23 0 807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 938 3027 (by decide +kernel)) (Block.ok.part holds19_23 0 807 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_21 1083 2883) (Block.part data19_22 0 938))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1083 2883 (by decide +kernel)) (Block.ok.part holds19_22 0 938 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_20 1228 2738) (Block.part data19_21 0 1083))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1228 2738 (by decide +kernel)) (Block.ok.part holds19_21 0 1083 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_19 1563 2403) (Block.part data19_20 0 1228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1563 2403 (by decide +kernel)) (Block.ok.part holds19_20 0 1228 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_18 1857 2109) (Block.part data19_19 0 1563))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1857 2109 (by decide +kernel)) (Block.ok.part holds19_19 0 1563 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_17 2112 1853) (Block.part data19_18 0 1857))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2112 1853 (by decide +kernel)) (Block.ok.part holds19_18 0 1857 (by decide +kernel)))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_16 2530 1436) (Block.part data19_17 0 2112))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2530 1436 (by decide +kernel)) (Block.ok.part holds19_17 0 2112 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_15 3028 938) (Block.part data19_16 0 2530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3028 938 (by decide +kernel)) (Block.ok.part holds19_16 0 2530 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_14 3607 359) (Block.part data19_15 0 3028))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3607 359 (by decide +kernel)) (Block.ok.part holds19_15 0 3028 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.part data19_14 235 3372)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_14 235 3372 (by decide +kernel))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_13 830 3136) (Block.part data19_14 0 235))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 830 3136 (by decide +kernel)) (Block.ok.part holds19_14 0 235 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_12 1492 2474) (Block.part data19_13 0 830))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 1492 2474 (by decide +kernel)) (Block.ok.part holds19_13 0 830 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_11 2179 1786) (Block.part data19_12 0 1492))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 2179 1786 (by decide +kernel)) (Block.ok.part holds19_12 0 1492 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_10 2866 1100) (Block.part data19_11 0 2179))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 2866 1100 (by decide +kernel)) (Block.ok.part holds19_11 0 2179 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_9 3435 531) (Block.part data19_10 0 2866))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3435 531 (by decide +kernel)) (Block.ok.part holds19_10 0 2866 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_8 3944 22) (Block.part data19_9 0 3435))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3944 22 (by decide +kernel)) (Block.ok.part holds19_9 0 3435 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.part data19_8 457 3487)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_8 457 3487 (by decide +kernel))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 849 3117) (Block.part data19_8 0 457))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 849 3117 (by decide +kernel)) (Block.ok.part holds19_8 0 457 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 1035 2931) (Block.part data19_7 0 849))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1035 2931 (by decide +kernel)) (Block.ok.part holds19_7 0 849 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 966 2999) (Block.part data19_6 0 1035))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 966 2999 (by decide +kernel)) (Block.ok.part holds19_6 0 1035 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 817 3149) (Block.part data19_5 0 966))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 817 3149 (by decide +kernel)) (Block.ok.part holds19_5 0 966 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 530 3436) (Block.part data19_4 0 817))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 530 3436 (by decide +kernel)) (Block.ok.part holds19_4 0 817 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 317 3649) (Block.part data19_3 0 530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 317 3649 (by decide +kernel)) (Block.ok.part holds19_3 0 530 (by decide +kernel)))

theorem holds18_1 : Block.ok 20 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 137 3829) (Block.part data19_2 0 317))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 137 3829 (by decide +kernel)) (Block.ok.part holds19_2 0 317 (by decide +kernel)))

theorem holds18_0 : Block.ok 20 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 137))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 137 (by decide +kernel)))

theorem holds17_34 : Block.ok 20 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_34 3923 6) data18_35)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 3923 6 (by decide +kernel)) holds18_35)

theorem holds17_33 : Block.ok 20 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_33 3802 127) (Block.part data18_34 0 3923))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 3802 127 (by decide +kernel)) (Block.ok.part holds18_34 0 3923 (by decide +kernel)))

theorem holds17_32 : Block.ok 20 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_32 3543 386) (Block.part data18_33 0 3802))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 3543 386 (by decide +kernel)) (Block.ok.part holds18_33 0 3802 (by decide +kernel)))

theorem holds17_31 : Block.ok 20 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_31 3228 701) (Block.part data18_32 0 3543))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3228 701 (by decide +kernel)) (Block.ok.part holds18_32 0 3543 (by decide +kernel)))

theorem holds17_30 : Block.ok 20 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_30 2970 959) (Block.part data18_31 0 3228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2970 959 (by decide +kernel)) (Block.ok.part holds18_31 0 3228 (by decide +kernel)))

theorem holds17_29 : Block.ok 20 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_29 2722 1208) (Block.part data18_30 0 2970))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 2722 1208 (by decide +kernel)) (Block.ok.part holds18_30 0 2970 (by decide +kernel)))

theorem holds17_28 : Block.ok 20 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_28 2521 1408) (Block.part data18_29 0 2722))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 2521 1408 (by decide +kernel)) (Block.ok.part holds18_29 0 2722 (by decide +kernel)))

theorem holds17_27 : Block.ok 20 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_27 2295 1634) (Block.part data18_28 0 2521))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 2295 1634 (by decide +kernel)) (Block.ok.part holds18_28 0 2521 (by decide +kernel)))

theorem holds17_26 : Block.ok 20 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_26 2030 1899) (Block.part data18_27 0 2295))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2030 1899 (by decide +kernel)) (Block.ok.part holds18_27 0 2295 (by decide +kernel)))

theorem holds17_25 : Block.ok 20 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_25 1731 2198) (Block.part data18_26 0 2030))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1731 2198 (by decide +kernel)) (Block.ok.part holds18_26 0 2030 (by decide +kernel)))

theorem holds17_24 : Block.ok 20 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_24 1463 2466) (Block.part data18_25 0 1731))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 1463 2466 (by decide +kernel)) (Block.ok.part holds18_25 0 1731 (by decide +kernel)))

theorem holds17_23 : Block.ok 20 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_23 1244 2686) (Block.part data18_24 0 1463))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 1244 2686 (by decide +kernel)) (Block.ok.part holds18_24 0 1463 (by decide +kernel)))

theorem holds17_22 : Block.ok 20 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_22 1246 2683) (Block.part data18_23 0 1244))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 1246 2683 (by decide +kernel)) (Block.ok.part holds18_23 0 1244 (by decide +kernel)))
