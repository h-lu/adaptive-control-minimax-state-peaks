module

public import PeakReview.Proofs.Edge20S011.Part00041

/-! Terminal root 20. The kernel checks every transition on 165,958 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_26 : Block.ok 20 data15_26 :=
  Block.pass (b := (Block.add (Block.part data16_28 2480 1530) (Block.part data16_29 0 2996))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_28 2480 1530 (by decide +kernel)) (Block.ok.part holds16_29 0 2996 (by decide +kernel)))

theorem holds15_25 : Block.ok 20 data15_25 :=
  Block.pass (b := (Block.add (Block.part data16_27 1786 2224) (Block.part data16_28 0 2480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 1786 2224 (by decide +kernel)) (Block.ok.part holds16_28 0 2480 (by decide +kernel)))

theorem holds15_24 : Block.ok 20 data15_24 :=
  Block.pass (b := (Block.add (Block.part data16_26 1156 2854) (Block.part data16_27 0 1786))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_26 1156 2854 (by decide +kernel)) (Block.ok.part holds16_27 0 1786 (by decide +kernel)))

theorem holds15_23 : Block.ok 20 data15_23 :=
  Block.pass (b := (Block.add (Block.part data16_25 492 3519) (Block.part data16_26 0 1156))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 492 3519 (by decide +kernel)) (Block.ok.part holds16_26 0 1156 (by decide +kernel)))

theorem holds15_22 : Block.ok 20 data15_22 :=
  Block.pass (b := (Block.add (Block.part data16_23 3795 215) (Block.add data16_24 (Block.part data16_25 0 492)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 3795 215 (by decide +kernel)) (Block.ok.add holds16_24 (Block.ok.part holds16_25 0 492 (by decide +kernel))))

theorem holds15_21 : Block.ok 20 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_22 3102 908) (Block.part data16_23 0 3795))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 3102 908 (by decide +kernel)) (Block.ok.part holds16_23 0 3795 (by decide +kernel)))

theorem holds15_20 : Block.ok 20 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_21 2407 1604) (Block.part data16_22 0 3102))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 2407 1604 (by decide +kernel)) (Block.ok.part holds16_22 0 3102 (by decide +kernel)))

theorem holds15_19 : Block.ok 20 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_20 1839 2171) (Block.part data16_21 0 2407))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 1839 2171 (by decide +kernel)) (Block.ok.part holds16_21 0 2407 (by decide +kernel)))

theorem holds15_18 : Block.ok 20 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_19 1255 2755) (Block.part data16_20 0 1839))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 1255 2755 (by decide +kernel)) (Block.ok.part holds16_20 0 1839 (by decide +kernel)))

theorem holds15_17 : Block.ok 20 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_18 803 3208) (Block.part data16_19 0 1255))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 803 3208 (by decide +kernel)) (Block.ok.part holds16_19 0 1255 (by decide +kernel)))

theorem holds15_16 : Block.ok 20 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_17 368 3642) (Block.part data16_18 0 803))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 368 3642 (by decide +kernel)) (Block.ok.part holds16_18 0 803 (by decide +kernel)))

theorem holds15_15 : Block.ok 20 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_15 3767 243) (Block.add data16_16 (Block.part data16_17 0 368)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3767 243 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 368 (by decide +kernel))))

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_14 3170 841) (Block.part data16_15 0 3767))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3170 841 (by decide +kernel)) (Block.ok.part holds16_15 0 3767 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_13 2622 1388) (Block.part data16_14 0 3170))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2622 1388 (by decide +kernel)) (Block.ok.part holds16_14 0 3170 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_12 2071 1939) (Block.part data16_13 0 2622))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2071 1939 (by decide +kernel)) (Block.ok.part holds16_13 0 2622 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_11 1690 2320) (Block.part data16_12 0 2071))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1690 2320 (by decide +kernel)) (Block.ok.part holds16_12 0 2071 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_10 1440 2571) (Block.part data16_11 0 1690))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1440 2571 (by decide +kernel)) (Block.ok.part holds16_11 0 1690 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_9 1240 2770) (Block.part data16_10 0 1440))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1240 2770 (by decide +kernel)) (Block.ok.part holds16_10 0 1440 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_8 1013 2997) (Block.part data16_9 0 1240))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1013 2997 (by decide +kernel)) (Block.ok.part holds16_9 0 1240 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 891 3120) (Block.part data16_8 0 1013))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 891 3120 (by decide +kernel)) (Block.ok.part holds16_8 0 1013 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 685 3325) (Block.part data16_7 0 891))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 685 3325 (by decide +kernel)) (Block.ok.part holds16_7 0 891 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 398 3612) (Block.part data16_6 0 685))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 398 3612 (by decide +kernel)) (Block.ok.part holds16_6 0 685 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 215 3795) (Block.part data16_5 0 398))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 215 3795 (by decide +kernel)) (Block.ok.part holds16_5 0 398 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 46 3965) (Block.part data16_4 0 215))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 46 3965 (by decide +kernel)) (Block.ok.part holds16_4 0 215 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_1 3989 21) (Block.add data16_2 (Block.part data16_3 0 46)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 3989 21 (by decide +kernel)) (Block.ok.add holds16_2 (Block.ok.part holds16_3 0 46 (by decide +kernel))))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.part data16_1 37 3952)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds16_1 37 3952 (by decide +kernel))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 37))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 37 (by decide +kernel)))

theorem holds14_28 : Block.ok 20 data14_28 :=
  Block.pass (b := (Block.add (Block.part data15_34 2837 1111) data15_35)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_34 2837 1111 (by decide +kernel)) holds15_35)

theorem holds14_27 : Block.ok 20 data14_27 :=
  Block.pass (b := (Block.add (Block.part data15_33 1876 2072) (Block.part data15_34 0 2837))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_33 1876 2072 (by decide +kernel)) (Block.ok.part holds15_34 0 2837 (by decide +kernel)))

theorem holds14_26 : Block.ok 20 data14_26 :=
  Block.pass (b := (Block.add (Block.part data15_32 889 3059) (Block.part data15_33 0 1876))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_32 889 3059 (by decide +kernel)) (Block.ok.part holds15_33 0 1876 (by decide +kernel)))

theorem holds14_25 : Block.ok 20 data14_25 :=
  Block.pass (b := (Block.add (Block.part data15_30 3850 98) (Block.add data15_31 (Block.part data15_32 0 889)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_30 3850 98 (by decide +kernel)) (Block.ok.add holds15_31 (Block.ok.part holds15_32 0 889 (by decide +kernel))))

theorem holds14_24 : Block.ok 20 data14_24 :=
  Block.pass (b := (Block.add (Block.part data15_29 2842 1106) (Block.part data15_30 0 3850))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_29 2842 1106 (by decide +kernel)) (Block.ok.part holds15_30 0 3850 (by decide +kernel)))

theorem holds14_23 : Block.ok 20 data14_23 :=
  Block.pass (b := (Block.add (Block.part data15_28 1750 2198) (Block.part data15_29 0 2842))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_28 1750 2198 (by decide +kernel)) (Block.ok.part holds15_29 0 2842 (by decide +kernel)))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_27 729 3219) (Block.part data15_28 0 1750))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_27 729 3219 (by decide +kernel)) (Block.ok.part holds15_28 0 1750 (by decide +kernel)))

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_25 3588 360) (Block.add data15_26 (Block.part data15_27 0 729)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 3588 360 (by decide +kernel)) (Block.ok.add holds15_26 (Block.ok.part holds15_27 0 729 (by decide +kernel))))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_24 2398 1550) (Block.part data15_25 0 3588))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 2398 1550 (by decide +kernel)) (Block.ok.part holds15_25 0 3588 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_23 1218 2731) (Block.part data15_24 0 2398))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 1218 2731 (by decide +kernel)) (Block.ok.part holds15_24 0 2398 (by decide +kernel)))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_22 73 3875) (Block.part data15_23 0 1218))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 73 3875 (by decide +kernel)) (Block.ok.part holds15_23 0 1218 (by decide +kernel)))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_20 2835 1113) (Block.add data15_21 (Block.part data15_22 0 73)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 2835 1113 (by decide +kernel)) (Block.ok.add holds15_21 (Block.ok.part holds15_22 0 73 (by decide +kernel))))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_19 1586 2362) (Block.part data15_20 0 2835))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 1586 2362 (by decide +kernel)) (Block.ok.part holds15_20 0 2835 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_18 468 3480) (Block.part data15_19 0 1586))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 468 3480 (by decide +kernel)) (Block.ok.part holds15_19 0 1586 (by decide +kernel)))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_16 3384 564) (Block.add data15_17 (Block.part data15_18 0 468)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 3384 564 (by decide +kernel)) (Block.ok.add holds15_17 (Block.ok.part holds15_18 0 468 (by decide +kernel))))
