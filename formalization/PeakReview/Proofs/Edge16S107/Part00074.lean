module

public import PeakReview.Proofs.Edge16S107.Part00067

/-! Terminal root 16. The kernel checks every transition on 166,853 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 3224 768) (Block.add data18_18 (Block.part data18_19 0 471)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 3224 768 (by decide +kernel)) (Block.ok.add holds18_18 (Block.ok.part holds18_19 0 471 (by decide +kernel))))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 2200 1791) (Block.part data18_17 0 3224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 2200 1791 (by decide +kernel)) (Block.ok.part holds18_17 0 3224 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 1132 2860) (Block.part data18_16 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1132 2860 (by decide +kernel)) (Block.ok.part holds18_16 0 2200 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 3975 16) (Block.add data18_14 (Block.part data18_15 0 1132)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3975 16 (by decide +kernel)) (Block.ok.add holds18_14 (Block.ok.part holds18_15 0 1132 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 2920 1072) (Block.part data18_13 0 3975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2920 1072 (by decide +kernel)) (Block.ok.part holds18_13 0 3975 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 1562 2429) (Block.part data18_12 0 2920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 1562 2429 (by decide +kernel)) (Block.ok.part holds18_12 0 2920 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 499 3493) (Block.part data18_11 0 1562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 499 3493 (by decide +kernel)) (Block.ok.part holds18_11 0 1562 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 3485 507) (Block.add data18_9 (Block.part data18_10 0 499)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3485 507 (by decide +kernel)) (Block.ok.add holds18_9 (Block.ok.part holds18_10 0 499 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 2540 1452) (Block.part data18_8 0 3485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2540 1452 (by decide +kernel)) (Block.ok.part holds18_8 0 3485 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 1616 2375) (Block.part data18_7 0 2540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1616 2375 (by decide +kernel)) (Block.ok.part holds18_7 0 2540 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 710 3282) (Block.part data18_6 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 710 3282 (by decide +kernel)) (Block.ok.part holds18_6 0 1616 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3516 476) (Block.add data18_4 (Block.part data18_5 0 710)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3516 476 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 710 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2392 1599) (Block.part data18_3 0 3516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2392 1599 (by decide +kernel)) (Block.ok.part holds18_3 0 3516 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1402 2590) (Block.part data18_2 0 2392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1402 2590 (by decide +kernel)) (Block.ok.part holds18_2 0 2392 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1402 (by decide +kernel)))

theorem holds16_48 : Block.ok 16 data16_48 :=
  Block.pass (b := (Block.add (Block.part data17_67 2852 1154) data17_68)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_67 2852 1154 (by decide +kernel)) holds17_68)

theorem holds16_47 : Block.ok 16 data16_47 :=
  Block.pass (b := (Block.add (Block.part data17_66 1491 2515) (Block.part data17_67 0 2852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_66 1491 2515 (by decide +kernel)) (Block.ok.part holds17_67 0 2852 (by decide +kernel)))

theorem holds16_46 : Block.ok 16 data16_46 :=
  Block.pass (b := (Block.add (Block.part data17_65 88 3917) (Block.part data17_66 0 1491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_65 88 3917 (by decide +kernel)) (Block.ok.part holds17_66 0 1491 (by decide +kernel)))

theorem holds16_45 : Block.ok 16 data16_45 :=
  Block.pass (b := (Block.add (Block.part data17_63 2678 1328) (Block.add data17_64 (Block.part data17_65 0 88)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_63 2678 1328 (by decide +kernel)) (Block.ok.add holds17_64 (Block.ok.part holds17_65 0 88 (by decide +kernel))))

theorem holds16_44 : Block.ok 16 data16_44 :=
  Block.pass (b := (Block.add (Block.part data17_62 1224 2781) (Block.part data17_63 0 2678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_62 1224 2781 (by decide +kernel)) (Block.ok.part holds17_63 0 2678 (by decide +kernel)))

theorem holds16_43 : Block.ok 16 data16_43 :=
  Block.pass (b := (Block.add (Block.part data17_60 3676 330) (Block.add data17_61 (Block.part data17_62 0 1224)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_60 3676 330 (by decide +kernel)) (Block.ok.add holds17_61 (Block.ok.part holds17_62 0 1224 (by decide +kernel))))

theorem holds16_42 : Block.ok 16 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_59 2111 1894) (Block.part data17_60 0 3676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_59 2111 1894 (by decide +kernel)) (Block.ok.part holds17_60 0 3676 (by decide +kernel)))

theorem holds16_41 : Block.ok 16 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_58 550 3456) (Block.part data17_59 0 2111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_58 550 3456 (by decide +kernel)) (Block.ok.part holds17_59 0 2111 (by decide +kernel)))

theorem holds16_40 : Block.ok 16 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_56 2924 1081) (Block.add data17_57 (Block.part data17_58 0 550)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_56 2924 1081 (by decide +kernel)) (Block.ok.add holds17_57 (Block.ok.part holds17_58 0 550 (by decide +kernel))))

theorem holds16_39 : Block.ok 16 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_55 1408 2598) (Block.part data17_56 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_55 1408 2598 (by decide +kernel)) (Block.ok.part holds17_56 0 2924 (by decide +kernel)))

theorem holds16_38 : Block.ok 16 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_53 3880 125) (Block.add data17_54 (Block.part data17_55 0 1408)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 3880 125 (by decide +kernel)) (Block.ok.add holds17_54 (Block.ok.part holds17_55 0 1408 (by decide +kernel))))

theorem holds16_37 : Block.ok 16 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_52 2305 1701) (Block.part data17_53 0 3880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_52 2305 1701 (by decide +kernel)) (Block.ok.part holds17_53 0 3880 (by decide +kernel)))

theorem holds16_36 : Block.ok 16 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_51 623 3383) (Block.part data17_52 0 2305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_51 623 3383 (by decide +kernel)) (Block.ok.part holds17_52 0 2305 (by decide +kernel)))

theorem holds16_35 : Block.ok 16 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_49 2925 1081) (Block.add data17_50 (Block.part data17_51 0 623)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_49 2925 1081 (by decide +kernel)) (Block.ok.add holds17_50 (Block.ok.part holds17_51 0 623 (by decide +kernel))))

theorem holds16_34 : Block.ok 16 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_48 1159 2847) (Block.part data17_49 0 2925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_48 1159 2847 (by decide +kernel)) (Block.ok.part holds17_49 0 2925 (by decide +kernel)))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_46 3325 681) (Block.add data17_47 (Block.part data17_48 0 1159)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 3325 681 (by decide +kernel)) (Block.ok.add holds17_47 (Block.ok.part holds17_48 0 1159 (by decide +kernel))))

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_45 1373 2633) (Block.part data17_46 0 3325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_45 1373 2633 (by decide +kernel)) (Block.ok.part holds17_46 0 3325 (by decide +kernel)))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_43 3591 414) (Block.add data17_44 (Block.part data17_45 0 1373)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 3591 414 (by decide +kernel)) (Block.ok.add holds17_44 (Block.ok.part holds17_45 0 1373 (by decide +kernel))))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_42 1870 2136) (Block.part data17_43 0 3591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 1870 2136 (by decide +kernel)) (Block.ok.part holds17_43 0 3591 (by decide +kernel)))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_41 128 3878) (Block.part data17_42 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 128 3878 (by decide +kernel)) (Block.ok.part holds17_42 0 1870 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_39 2221 1785) (Block.add data17_40 (Block.part data17_41 0 128)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 2221 1785 (by decide +kernel)) (Block.ok.add holds17_40 (Block.ok.part holds17_41 0 128 (by decide +kernel))))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_38 402 3604) (Block.part data17_39 0 2221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 402 3604 (by decide +kernel)) (Block.ok.part holds17_39 0 2221 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_36 2548 1458) (Block.add data17_37 (Block.part data17_38 0 402)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 2548 1458 (by decide +kernel)) (Block.ok.add holds17_37 (Block.ok.part holds17_38 0 402 (by decide +kernel))))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_35 783 3223) (Block.part data17_36 0 2548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 783 3223 (by decide +kernel)) (Block.ok.part holds17_36 0 2548 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_33 2952 1054) (Block.add data17_34 (Block.part data17_35 0 783)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 2952 1054 (by decide +kernel)) (Block.ok.add holds17_34 (Block.ok.part holds17_35 0 783 (by decide +kernel))))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_32 1119 2887) (Block.part data17_33 0 2952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 1119 2887 (by decide +kernel)) (Block.ok.part holds17_33 0 2952 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_30 3364 642) (Block.add data17_31 (Block.part data17_32 0 1119)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3364 642 (by decide +kernel)) (Block.ok.add holds17_31 (Block.ok.part holds17_32 0 1119 (by decide +kernel))))
