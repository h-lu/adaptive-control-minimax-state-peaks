module

public import PeakReview.Proofs.Edge16S031.Part00041

/-! Terminal root 16. The kernel checks every transition on 168,297 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_35 853 3129) (Block.part data21_36 0 481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 853 3129 (by decide +kernel)) (Block.ok.part holds21_36 0 481 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_34 1290 2692) (Block.part data21_35 0 853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 1290 2692 (by decide +kernel)) (Block.ok.part holds21_35 0 853 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_33 1572 2410) (Block.part data21_34 0 1290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 1572 2410 (by decide +kernel)) (Block.ok.part holds21_34 0 1290 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_32 1866 2116) (Block.part data21_33 0 1572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 1866 2116 (by decide +kernel)) (Block.ok.part holds21_33 0 1572 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_31 2277 1705) (Block.part data21_32 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 2277 1705 (by decide +kernel)) (Block.ok.part holds21_32 0 1866 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_30 2595 1387) (Block.part data21_31 0 2277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 2595 1387 (by decide +kernel)) (Block.ok.part holds21_31 0 2277 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_29 3095 887) (Block.part data21_30 0 2595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 3095 887 (by decide +kernel)) (Block.ok.part holds21_30 0 2595 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_28 3659 323) (Block.part data21_29 0 3095))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 3659 323 (by decide +kernel)) (Block.ok.part holds21_29 0 3095 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.part data21_28 41 3618)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_28 41 3618 (by decide +kernel))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_27 345 3637) (Block.part data21_28 0 41))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 345 3637 (by decide +kernel)) (Block.ok.part holds21_28 0 41 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_26 638 3344) (Block.part data21_27 0 345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 638 3344 (by decide +kernel)) (Block.ok.part holds21_27 0 345 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_25 1094 2888) (Block.part data21_26 0 638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1094 2888 (by decide +kernel)) (Block.ok.part holds21_26 0 638 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_24 1398 2584) (Block.part data21_25 0 1094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 1398 2584 (by decide +kernel)) (Block.ok.part holds21_25 0 1094 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_23 1559 2423) (Block.part data21_24 0 1398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 1559 2423 (by decide +kernel)) (Block.ok.part holds21_24 0 1398 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_22 1800 2182) (Block.part data21_23 0 1559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 1800 2182 (by decide +kernel)) (Block.ok.part holds21_23 0 1559 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_21 2200 1782) (Block.part data21_22 0 1800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 2200 1782 (by decide +kernel)) (Block.ok.part holds21_22 0 1800 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_20 2515 1467) (Block.part data21_21 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2515 1467 (by decide +kernel)) (Block.ok.part holds21_21 0 2200 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_19 2823 1159) (Block.part data21_20 0 2515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2823 1159 (by decide +kernel)) (Block.ok.part holds21_20 0 2515 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_18 3002 980) (Block.part data21_19 0 2823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 3002 980 (by decide +kernel)) (Block.ok.part holds21_19 0 2823 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_17 3131 851) (Block.part data21_18 0 3002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3131 851 (by decide +kernel)) (Block.ok.part holds21_18 0 3002 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_16 3296 686) (Block.part data21_17 0 3131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3296 686 (by decide +kernel)) (Block.ok.part holds21_17 0 3131 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_15 3434 548) (Block.part data21_16 0 3296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3434 548 (by decide +kernel)) (Block.ok.part holds21_16 0 3296 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_14 3589 393) (Block.part data21_15 0 3434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 3589 393 (by decide +kernel)) (Block.ok.part holds21_15 0 3434 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_13 3770 212) (Block.part data21_14 0 3589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3770 212 (by decide +kernel)) (Block.ok.part holds21_14 0 3589 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_12 3781 201) (Block.part data21_13 0 3770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3781 201 (by decide +kernel)) (Block.ok.part holds21_13 0 3770 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_11 3755 227) (Block.part data21_12 0 3781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3755 227 (by decide +kernel)) (Block.ok.part holds21_12 0 3781 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 3940 42) (Block.part data21_11 0 3755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3940 42 (by decide +kernel)) (Block.ok.part holds21_11 0 3755 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 3923 59) (Block.part data21_10 0 3940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3923 59 (by decide +kernel)) (Block.ok.part holds21_10 0 3940 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 3749 233) (Block.part data21_9 0 3923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3749 233 (by decide +kernel)) (Block.ok.part holds21_9 0 3923 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 3650 332) (Block.part data21_8 0 3749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3650 332 (by decide +kernel)) (Block.ok.part holds21_8 0 3749 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 3790 192) (Block.part data21_7 0 3650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3790 192 (by decide +kernel)) (Block.ok.part holds21_7 0 3650 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.part data21_6 50 3740)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 50 3740 (by decide +kernel))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_5 148 3834) (Block.part data21_6 0 50))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 148 3834 (by decide +kernel)) (Block.ok.part holds21_6 0 50 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 141 3841) (Block.part data21_5 0 148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 141 3841 (by decide +kernel)) (Block.ok.part holds21_5 0 148 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 228 3754) (Block.part data21_4 0 141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 228 3754 (by decide +kernel)) (Block.ok.part holds21_4 0 141 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 284 3698) (Block.part data21_3 0 228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 284 3698 (by decide +kernel)) (Block.ok.part holds21_3 0 228 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 245 3737) (Block.part data21_2 0 284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 245 3737 (by decide +kernel)) (Block.ok.part holds21_2 0 284 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 245 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.part data20_52 543 3466)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_52 543 3466 (by decide +kernel))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_51 840 3169) (Block.part data20_52 0 543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 840 3169 (by decide +kernel)) (Block.ok.part holds20_52 0 543 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_50 1090 2918) (Block.part data20_51 0 840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 1090 2918 (by decide +kernel)) (Block.ok.part holds20_51 0 840 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_49 1354 2655) (Block.part data20_50 0 1090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 1354 2655 (by decide +kernel)) (Block.ok.part holds20_50 0 1090 (by decide +kernel)))
