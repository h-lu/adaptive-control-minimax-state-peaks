module

public import PeakReview.Proofs.Edge16S081.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,072 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_25 83 3912) (Block.part data24_26 0 394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 83 3912 (by decide +kernel)) (Block.ok.part holds24_26 0 394 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_23 3669 327) (Block.add data24_24 (Block.part data24_25 0 83)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 3669 327 (by decide +kernel)) (Block.ok.add holds24_24 (Block.ok.part holds24_25 0 83 (by decide +kernel))))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_22 3275 720) (Block.part data24_23 0 3669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 3275 720 (by decide +kernel)) (Block.ok.part holds24_23 0 3669 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_21 2805 1191) (Block.part data24_22 0 3275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 2805 1191 (by decide +kernel)) (Block.ok.part holds24_22 0 3275 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_20 2447 1548) (Block.part data24_21 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 2447 1548 (by decide +kernel)) (Block.ok.part holds24_21 0 2805 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_19 1917 2079) (Block.part data24_20 0 2447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 1917 2079 (by decide +kernel)) (Block.ok.part holds24_20 0 2447 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_18 1489 2506) (Block.part data24_19 0 1917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 1489 2506 (by decide +kernel)) (Block.ok.part holds24_19 0 1917 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_17 1054 2941) (Block.part data24_18 0 1489))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 1054 2941 (by decide +kernel)) (Block.ok.part holds24_18 0 1489 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_16 678 3318) (Block.part data24_17 0 1054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 678 3318 (by decide +kernel)) (Block.ok.part holds24_17 0 1054 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_15 256 3739) (Block.part data24_16 0 678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 256 3739 (by decide +kernel)) (Block.ok.part holds24_16 0 678 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_13 3834 161) (Block.add data24_14 (Block.part data24_15 0 256)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 3834 161 (by decide +kernel)) (Block.ok.add holds24_14 (Block.ok.part holds24_15 0 256 (by decide +kernel))))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_12 3230 765) (Block.part data24_13 0 3834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 3230 765 (by decide +kernel)) (Block.ok.part holds24_13 0 3834 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_11 2655 1341) (Block.part data24_12 0 3230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 2655 1341 (by decide +kernel)) (Block.ok.part holds24_12 0 3230 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_10 2032 1963) (Block.part data24_11 0 2655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 2032 1963 (by decide +kernel)) (Block.ok.part holds24_11 0 2655 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_9 1584 2412) (Block.part data24_10 0 2032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 1584 2412 (by decide +kernel)) (Block.ok.part holds24_10 0 2032 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_8 1097 2898) (Block.part data24_9 0 1584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 1097 2898 (by decide +kernel)) (Block.ok.part holds24_9 0 1584 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 699 3297) (Block.part data24_8 0 1097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 699 3297 (by decide +kernel)) (Block.ok.part holds24_8 0 1097 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_6 256 3739) (Block.part data24_7 0 699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 256 3739 (by decide +kernel)) (Block.ok.part holds24_7 0 699 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 3804 192) (Block.add data24_5 (Block.part data24_6 0 256)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 3804 192 (by decide +kernel)) (Block.ok.add holds24_5 (Block.ok.part holds24_6 0 256 (by decide +kernel))))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 3423 572) (Block.part data24_4 0 3804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 3423 572 (by decide +kernel)) (Block.ok.part holds24_4 0 3804 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 3241 755) (Block.part data24_3 0 3423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 3241 755 (by decide +kernel)) (Block.ok.part holds24_3 0 3423 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3277 718) (Block.part data24_2 0 3241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3277 718 (by decide +kernel)) (Block.ok.part holds24_2 0 3241 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3485 510) (Block.part data24_1 0 3277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3485 510 (by decide +kernel)) (Block.ok.part holds24_1 0 3277 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3485)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3485 (by decide +kernel))

theorem holds22_52 : Block.ok 16 data22_52 :=
  Block.pass (b := (Block.part data23_55 82 3900)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_55 82 3900 (by decide +kernel))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part data23_53 3950 31) (Block.add data23_54 (Block.part data23_55 0 82)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_53 3950 31 (by decide +kernel)) (Block.ok.add holds23_54 (Block.ok.part holds23_55 0 82 (by decide +kernel))))

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part data23_52 3818 163) (Block.part data23_53 0 3950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_52 3818 163 (by decide +kernel)) (Block.ok.part holds23_53 0 3950 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.add (Block.part data23_51 3593 388) (Block.part data23_52 0 3818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_51 3593 388 (by decide +kernel)) (Block.ok.part holds23_52 0 3818 (by decide +kernel)))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part data23_50 3466 515) (Block.part data23_51 0 3593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_50 3466 515 (by decide +kernel)) (Block.ok.part holds23_51 0 3593 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part data23_49 3380 602) (Block.part data23_50 0 3466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_49 3380 602 (by decide +kernel)) (Block.ok.part holds23_50 0 3466 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_48 3468 513) (Block.part data23_49 0 3380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_48 3468 513 (by decide +kernel)) (Block.ok.part holds23_49 0 3380 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_47 3330 651) (Block.part data23_48 0 3468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_47 3330 651 (by decide +kernel)) (Block.ok.part holds23_48 0 3468 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_46 3204 777) (Block.part data23_47 0 3330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_46 3204 777 (by decide +kernel)) (Block.ok.part holds23_47 0 3330 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_45 3037 944) (Block.part data23_46 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_45 3037 944 (by decide +kernel)) (Block.ok.part holds23_46 0 3204 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_44 2887 1094) (Block.part data23_45 0 3037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_44 2887 1094 (by decide +kernel)) (Block.ok.part holds23_45 0 3037 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_43 2737 1245) (Block.part data23_44 0 2887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_43 2737 1245 (by decide +kernel)) (Block.ok.part holds23_44 0 2887 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_42 2554 1427) (Block.part data23_43 0 2737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 2554 1427 (by decide +kernel)) (Block.ok.part holds23_43 0 2737 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_41 2385 1596) (Block.part data23_42 0 2554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 2385 1596 (by decide +kernel)) (Block.ok.part holds23_42 0 2554 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_40 2214 1767) (Block.part data23_41 0 2385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 2214 1767 (by decide +kernel)) (Block.ok.part holds23_41 0 2385 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_39 2160 1821) (Block.part data23_40 0 2214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 2160 1821 (by decide +kernel)) (Block.ok.part holds23_40 0 2214 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_38 2064 1917) (Block.part data23_39 0 2160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 2064 1917 (by decide +kernel)) (Block.ok.part holds23_39 0 2160 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_37 1960 2022) (Block.part data23_38 0 2064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 1960 2022 (by decide +kernel)) (Block.ok.part holds23_38 0 2064 (by decide +kernel)))
