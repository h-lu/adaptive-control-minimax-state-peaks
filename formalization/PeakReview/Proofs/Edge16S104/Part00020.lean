module

public import PeakReview.Proofs.Edge16S104.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,700 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S005.data0_12 190 3552) (Block.part Edge16S104S006.data0_0 0 1547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S005.holds0_12 190 3552 (by decide +kernel)) (Block.ok.part Edge16S104S006.holds0_0 0 1547 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S005.data0_10 2516 1225) (Block.add Edge16S104S005.data0_11 (Block.part Edge16S104S005.data0_12 0 190)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S005.holds0_10 2516 1225 (by decide +kernel)) (Block.ok.add Edge16S104S005.holds0_11 (Block.ok.part Edge16S104S005.holds0_12 0 190 (by decide +kernel))))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S005.data0_9 1098 2643) (Block.part Edge16S104S005.data0_10 0 2516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S005.holds0_9 1098 2643 (by decide +kernel)) (Block.ok.part Edge16S104S005.holds0_10 0 2516 (by decide +kernel)))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S005.data0_7 3397 344) (Block.add Edge16S104S005.data0_8 (Block.part Edge16S104S005.data0_9 0 1098)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S005.holds0_7 3397 344 (by decide +kernel)) (Block.ok.add Edge16S104S005.holds0_8 (Block.ok.part Edge16S104S005.holds0_9 0 1098 (by decide +kernel))))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S005.data0_6 1947 1794) (Block.part Edge16S104S005.data0_7 0 3397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S005.holds0_6 1947 1794 (by decide +kernel)) (Block.ok.part Edge16S104S005.holds0_7 0 3397 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S005.data0_5 680 3061) (Block.part Edge16S104S005.data0_6 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S005.holds0_5 680 3061 (by decide +kernel)) (Block.ok.part Edge16S104S005.holds0_6 0 1947 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S005.data0_3 3204 537) (Block.add Edge16S104S005.data0_4 (Block.part Edge16S104S005.data0_5 0 680)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S005.holds0_3 3204 537 (by decide +kernel)) (Block.ok.add Edge16S104S005.holds0_4 (Block.ok.part Edge16S104S005.holds0_5 0 680 (by decide +kernel))))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S005.data0_2 2040 1701) (Block.part Edge16S104S005.data0_3 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S005.holds0_2 2040 1701 (by decide +kernel)) (Block.ok.part Edge16S104S005.holds0_3 0 3204 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S005.data0_1 845 2896) (Block.part Edge16S104S005.data0_2 0 2040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S005.holds0_1 845 2896 (by decide +kernel)) (Block.ok.part Edge16S104S005.holds0_2 0 2040 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S004.data0_12 3424 318) (Block.add Edge16S104S005.data0_0 (Block.part Edge16S104S005.data0_1 0 845)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S004.holds0_12 3424 318 (by decide +kernel)) (Block.ok.add Edge16S104S005.holds0_0 (Block.ok.part Edge16S104S005.holds0_1 0 845 (by decide +kernel))))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S004.data0_11 2163 1578) (Block.part Edge16S104S004.data0_12 0 3424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S004.holds0_11 2163 1578 (by decide +kernel)) (Block.ok.part Edge16S104S004.holds0_12 0 3424 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S004.data0_10 1071 2670) (Block.part Edge16S104S004.data0_11 0 2163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S004.holds0_10 1071 2670 (by decide +kernel)) (Block.ok.part Edge16S104S004.holds0_11 0 2163 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S004.data0_8 3706 36) (Block.add Edge16S104S004.data0_9 (Block.part Edge16S104S004.data0_10 0 1071)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S004.holds0_8 3706 36 (by decide +kernel)) (Block.ok.add Edge16S104S004.holds0_9 (Block.ok.part Edge16S104S004.holds0_10 0 1071 (by decide +kernel))))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S004.data0_7 2612 1129) (Block.part Edge16S104S004.data0_8 0 3706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S004.holds0_7 2612 1129 (by decide +kernel)) (Block.ok.part Edge16S104S004.holds0_8 0 3706 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S004.data0_6 1572 2169) (Block.part Edge16S104S004.data0_7 0 2612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S004.holds0_6 1572 2169 (by decide +kernel)) (Block.ok.part Edge16S104S004.holds0_7 0 2612 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S004.data0_5 318 3423) (Block.part Edge16S104S004.data0_6 0 1572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S004.holds0_5 318 3423 (by decide +kernel)) (Block.ok.part Edge16S104S004.holds0_6 0 1572 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S004.data0_3 2917 824) (Block.add Edge16S104S004.data0_4 (Block.part Edge16S104S004.data0_5 0 318)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S004.holds0_3 2917 824 (by decide +kernel)) (Block.ok.add Edge16S104S004.holds0_4 (Block.ok.part Edge16S104S004.holds0_5 0 318 (by decide +kernel))))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S004.data0_2 1754 1987) (Block.part Edge16S104S004.data0_3 0 2917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S004.holds0_2 1754 1987 (by decide +kernel)) (Block.ok.part Edge16S104S004.holds0_3 0 2917 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S004.data0_1 684 3057) (Block.part Edge16S104S004.data0_2 0 1754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S004.holds0_1 684 3057 (by decide +kernel)) (Block.ok.part Edge16S104S004.holds0_2 0 1754 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S003.data0_12 3278 464) (Block.add Edge16S104S004.data0_0 (Block.part Edge16S104S004.data0_1 0 684)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S003.holds0_12 3278 464 (by decide +kernel)) (Block.ok.add Edge16S104S004.holds0_0 (Block.ok.part Edge16S104S004.holds0_1 0 684 (by decide +kernel))))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S003.data0_11 2191 1550) (Block.part Edge16S104S003.data0_12 0 3278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S003.holds0_11 2191 1550 (by decide +kernel)) (Block.ok.part Edge16S104S003.holds0_12 0 3278 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S003.data0_10 1110 2631) (Block.part Edge16S104S003.data0_11 0 2191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S003.holds0_10 1110 2631 (by decide +kernel)) (Block.ok.part Edge16S104S003.holds0_11 0 2191 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S003.data0_9 83 3658) (Block.part Edge16S104S003.data0_10 0 1110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S003.holds0_9 83 3658 (by decide +kernel)) (Block.ok.part Edge16S104S003.holds0_10 0 1110 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S003.data0_7 2941 800) (Block.add Edge16S104S003.data0_8 (Block.part Edge16S104S003.data0_9 0 83)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S003.holds0_7 2941 800 (by decide +kernel)) (Block.ok.add Edge16S104S003.holds0_8 (Block.ok.part Edge16S104S003.holds0_9 0 83 (by decide +kernel))))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S003.data0_6 2008 1733) (Block.part Edge16S104S003.data0_7 0 2941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S003.holds0_6 2008 1733 (by decide +kernel)) (Block.ok.part Edge16S104S003.holds0_7 0 2941 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S003.data0_5 1217 2524) (Block.part Edge16S104S003.data0_6 0 2008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S003.holds0_5 1217 2524 (by decide +kernel)) (Block.ok.part Edge16S104S003.holds0_6 0 2008 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S003.data0_4 515 3227) (Block.part Edge16S104S003.data0_5 0 1217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S003.holds0_4 515 3227 (by decide +kernel)) (Block.ok.part Edge16S104S003.holds0_5 0 1217 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S003.data0_2 3499 242) (Block.add Edge16S104S003.data0_3 (Block.part Edge16S104S003.data0_4 0 515)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S003.holds0_2 3499 242 (by decide +kernel)) (Block.ok.add Edge16S104S003.holds0_3 (Block.ok.part Edge16S104S003.holds0_4 0 515 (by decide +kernel))))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S003.data0_1 2657 1084) (Block.part Edge16S104S003.data0_2 0 3499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S003.holds0_1 2657 1084 (by decide +kernel)) (Block.ok.part Edge16S104S003.holds0_2 0 3499 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S003.data0_0 1724 2017) (Block.part Edge16S104S003.data0_1 0 2657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S003.holds0_0 1724 2017 (by decide +kernel)) (Block.ok.part Edge16S104S003.holds0_1 0 2657 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S002.data0_12 967 2775) (Block.part Edge16S104S003.data0_0 0 1724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S002.holds0_12 967 2775 (by decide +kernel)) (Block.ok.part Edge16S104S003.holds0_0 0 1724 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S002.data0_11 216 3525) (Block.part Edge16S104S002.data0_12 0 967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S002.holds0_11 216 3525 (by decide +kernel)) (Block.ok.part Edge16S104S002.holds0_12 0 967 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S002.data0_9 3273 468) (Block.add Edge16S104S002.data0_10 (Block.part Edge16S104S002.data0_11 0 216)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S002.holds0_9 3273 468 (by decide +kernel)) (Block.ok.add Edge16S104S002.holds0_10 (Block.ok.part Edge16S104S002.holds0_11 0 216 (by decide +kernel))))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S002.data0_8 2602 1140) (Block.part Edge16S104S002.data0_9 0 3273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S002.holds0_8 2602 1140 (by decide +kernel)) (Block.ok.part Edge16S104S002.holds0_9 0 3273 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S002.data0_7 2025 1716) (Block.part Edge16S104S002.data0_8 0 2602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S002.holds0_7 2025 1716 (by decide +kernel)) (Block.ok.part Edge16S104S002.holds0_8 0 2602 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S002.data0_6 1527 2214) (Block.part Edge16S104S002.data0_7 0 2025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S002.holds0_6 1527 2214 (by decide +kernel)) (Block.ok.part Edge16S104S002.holds0_7 0 2025 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S002.data0_5 941 2800) (Block.part Edge16S104S002.data0_6 0 1527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S002.holds0_5 941 2800 (by decide +kernel)) (Block.ok.part Edge16S104S002.holds0_6 0 1527 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S002.data0_4 242 3500) (Block.part Edge16S104S002.data0_5 0 941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S002.holds0_4 242 3500 (by decide +kernel)) (Block.ok.part Edge16S104S002.holds0_5 0 941 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S002.data0_2 3403 338) (Block.add Edge16S104S002.data0_3 (Block.part Edge16S104S002.data0_4 0 242)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S002.holds0_2 3403 338 (by decide +kernel)) (Block.ok.add Edge16S104S002.holds0_3 (Block.ok.part Edge16S104S002.holds0_4 0 242 (by decide +kernel))))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S002.data0_1 2819 922) (Block.part Edge16S104S002.data0_2 0 3403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S002.holds0_1 2819 922 (by decide +kernel)) (Block.ok.part Edge16S104S002.holds0_2 0 3403 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S002.data0_0 2215 1526) (Block.part Edge16S104S002.data0_1 0 2819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S002.holds0_0 2215 1526 (by decide +kernel)) (Block.ok.part Edge16S104S002.holds0_1 0 2819 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S104S001.data0_12 1638 2104) (Block.part Edge16S104S002.data0_0 0 2215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S104S001.holds0_12 1638 2104 (by decide +kernel)) (Block.ok.part Edge16S104S002.holds0_0 0 2215 (by decide +kernel)))
