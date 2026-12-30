module

public import PeakReview.Proofs.Edge16S092.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,085 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_25 2520 1445) (Block.part data23_26 0 2662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 2520 1445 (by decide +kernel)) (Block.ok.part holds23_26 0 2662 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_24 2501 1463) (Block.part data23_25 0 2520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 2501 1463 (by decide +kernel)) (Block.ok.part holds23_25 0 2520 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_23 2477 1488) (Block.part data23_24 0 2501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 2477 1488 (by decide +kernel)) (Block.ok.part holds23_24 0 2501 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_22 2487 1478) (Block.part data23_23 0 2477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 2487 1478 (by decide +kernel)) (Block.ok.part holds23_23 0 2477 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_21 2437 1527) (Block.part data23_22 0 2487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 2437 1527 (by decide +kernel)) (Block.ok.part holds23_22 0 2487 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_20 2534 1431) (Block.part data23_21 0 2437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 2534 1431 (by decide +kernel)) (Block.ok.part holds23_21 0 2437 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_19 2610 1354) (Block.part data23_20 0 2534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2610 1354 (by decide +kernel)) (Block.ok.part holds23_20 0 2534 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_18 2754 1211) (Block.part data23_19 0 2610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 2754 1211 (by decide +kernel)) (Block.ok.part holds23_19 0 2610 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_17 2741 1223) (Block.part data23_18 0 2754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 2741 1223 (by decide +kernel)) (Block.ok.part holds23_18 0 2754 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_16 2771 1194) (Block.part data23_17 0 2741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 2771 1194 (by decide +kernel)) (Block.ok.part holds23_17 0 2741 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_15 2897 1068) (Block.part data23_16 0 2771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 2897 1068 (by decide +kernel)) (Block.ok.part holds23_16 0 2771 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_14 3216 748) (Block.part data23_15 0 2897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 3216 748 (by decide +kernel)) (Block.ok.part holds23_15 0 2897 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_13 3577 388) (Block.part data23_14 0 3216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 3577 388 (by decide +kernel)) (Block.ok.part holds23_14 0 3216 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_12 3949 15) (Block.part data23_13 0 3577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 3949 15 (by decide +kernel)) (Block.ok.part holds23_13 0 3577 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.part data23_12 367 3582)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_12 367 3582 (by decide +kernel))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_11 928 3037) (Block.part data23_12 0 367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 928 3037 (by decide +kernel)) (Block.ok.part holds23_12 0 367 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_10 1411 2554) (Block.part data23_11 0 928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 1411 2554 (by decide +kernel)) (Block.ok.part holds23_11 0 928 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_9 1861 2103) (Block.part data23_10 0 1411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1861 2103 (by decide +kernel)) (Block.ok.part holds23_10 0 1411 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_8 2303 1662) (Block.part data23_9 0 1861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2303 1662 (by decide +kernel)) (Block.ok.part holds23_9 0 1861 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_7 2896 1068) (Block.part data23_8 0 2303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2896 1068 (by decide +kernel)) (Block.ok.part holds23_8 0 2303 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 3879 86) (Block.part data23_7 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 3879 86 (by decide +kernel)) (Block.ok.part holds23_7 0 2896 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.part data23_6 698 3181)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_6 698 3181 (by decide +kernel))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_5 1111 2854) (Block.part data23_6 0 698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1111 2854 (by decide +kernel)) (Block.ok.part holds23_6 0 698 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_4 1538 2426) (Block.part data23_5 0 1111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1538 2426 (by decide +kernel)) (Block.ok.part holds23_5 0 1111 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2061 1904) (Block.part data23_4 0 1538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2061 1904 (by decide +kernel)) (Block.ok.part holds23_4 0 1538 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2442 1522) (Block.part data23_3 0 2061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2442 1522 (by decide +kernel)) (Block.ok.part holds23_3 0 2061 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2899 1066) (Block.part data23_2 0 2442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2899 1066 (by decide +kernel)) (Block.ok.part holds23_2 0 2442 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3398 566) (Block.part data23_1 0 2899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3398 566 (by decide +kernel)) (Block.ok.part holds23_1 0 2899 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3398)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3398 (by decide +kernel))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.part data22_51 415 3553)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_51 415 3553 (by decide +kernel))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part data22_50 650 3317) (Block.part data22_51 0 415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 650 3317 (by decide +kernel)) (Block.ok.part holds22_51 0 415 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part data22_49 469 3499) (Block.part data22_50 0 650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 469 3499 (by decide +kernel)) (Block.ok.part holds22_50 0 650 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_48 171 3796) (Block.part data22_49 0 469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 171 3796 (by decide +kernel)) (Block.ok.part holds22_49 0 469 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_46 3896 72) (Block.add data22_47 (Block.part data22_48 0 171)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 3896 72 (by decide +kernel)) (Block.ok.add holds22_47 (Block.ok.part holds22_48 0 171 (by decide +kernel))))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_45 3807 160) (Block.part data22_46 0 3896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 3807 160 (by decide +kernel)) (Block.ok.part holds22_46 0 3896 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_44 3787 180) (Block.part data22_45 0 3807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 3787 180 (by decide +kernel)) (Block.ok.part holds22_45 0 3807 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_43 3743 225) (Block.part data22_44 0 3787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 3743 225 (by decide +kernel)) (Block.ok.part holds22_44 0 3787 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_42 3797 170) (Block.part data22_43 0 3743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 3797 170 (by decide +kernel)) (Block.ok.part holds22_43 0 3743 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_41 3882 85) (Block.part data22_42 0 3797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 3882 85 (by decide +kernel)) (Block.ok.part holds22_42 0 3797 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_40 3843 125) (Block.part data22_41 0 3882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 3843 125 (by decide +kernel)) (Block.ok.part holds22_41 0 3882 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_39 3833 134) (Block.part data22_40 0 3843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 3833 134 (by decide +kernel)) (Block.ok.part holds22_40 0 3843 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_38 3750 217) (Block.part data22_39 0 3833))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 3750 217 (by decide +kernel)) (Block.ok.part holds22_39 0 3833 (by decide +kernel)))
