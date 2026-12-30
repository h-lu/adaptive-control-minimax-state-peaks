module

public import PeakReview.Proofs.Edge16S095.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,931 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 1045 2922) (Block.part data23_6 0 208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 1045 2922 (by decide +kernel)) (Block.ok.part holds23_6 0 208 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 1738 2229) (Block.part data23_5 0 1045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 1738 2229 (by decide +kernel)) (Block.ok.part holds23_5 0 1045 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 2649 1317) (Block.part data23_4 0 1738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2649 1317 (by decide +kernel)) (Block.ok.part holds23_4 0 1738 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_2 3604 363) (Block.part data23_3 0 2649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 3604 363 (by decide +kernel)) (Block.ok.part holds23_3 0 2649 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.part data23_2 715 2889)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_2 715 2889 (by decide +kernel))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1555 2412) (Block.part data23_2 0 715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1555 2412 (by decide +kernel)) (Block.ok.part holds23_2 0 715 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2560 1406) (Block.part data23_1 0 1555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2560 1406 (by decide +kernel)) (Block.ok.part holds23_1 0 1555 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2560)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2560 (by decide +kernel))

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.part data22_47 491 3523)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_47 491 3523 (by decide +kernel))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.add (Block.part data22_46 884 3129) (Block.part data22_47 0 491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 884 3129 (by decide +kernel)) (Block.ok.part holds22_47 0 491 (by decide +kernel)))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part data22_45 1003 3010) (Block.part data22_46 0 884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 1003 3010 (by decide +kernel)) (Block.ok.part holds22_46 0 884 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part data22_44 1109 2904) (Block.part data22_45 0 1003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 1109 2904 (by decide +kernel)) (Block.ok.part holds22_45 0 1003 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_43 1130 2883) (Block.part data22_44 0 1109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 1130 2883 (by decide +kernel)) (Block.ok.part holds22_44 0 1109 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_42 1543 2470) (Block.part data22_43 0 1130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 1543 2470 (by decide +kernel)) (Block.ok.part holds22_43 0 1130 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_41 2110 1903) (Block.part data22_42 0 1543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 2110 1903 (by decide +kernel)) (Block.ok.part holds22_42 0 1543 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_40 2479 1534) (Block.part data22_41 0 2110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 2479 1534 (by decide +kernel)) (Block.ok.part holds22_41 0 2110 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_39 2812 1201) (Block.part data22_40 0 2479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 2812 1201 (by decide +kernel)) (Block.ok.part holds22_40 0 2479 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_38 3024 989) (Block.part data22_39 0 2812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 3024 989 (by decide +kernel)) (Block.ok.part holds22_39 0 2812 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_37 3164 849) (Block.part data22_38 0 3024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 3164 849 (by decide +kernel)) (Block.ok.part holds22_38 0 3024 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_36 3552 461) (Block.part data22_37 0 3164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 3552 461 (by decide +kernel)) (Block.ok.part holds22_37 0 3164 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_35 3859 154) (Block.part data22_36 0 3552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 3859 154 (by decide +kernel)) (Block.ok.part holds22_36 0 3552 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.part data22_35 429 3430)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_35 429 3430 (by decide +kernel))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_34 1107 2906) (Block.part data22_35 0 429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 1107 2906 (by decide +kernel)) (Block.ok.part holds22_35 0 429 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_33 1455 2558) (Block.part data22_34 0 1107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 1455 2558 (by decide +kernel)) (Block.ok.part holds22_34 0 1107 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_32 1868 2145) (Block.part data22_33 0 1455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 1868 2145 (by decide +kernel)) (Block.ok.part holds22_33 0 1455 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_31 2282 1731) (Block.part data22_32 0 1868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 2282 1731 (by decide +kernel)) (Block.ok.part holds22_32 0 1868 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part data22_30 2470 1543) (Block.part data22_31 0 2282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 2470 1543 (by decide +kernel)) (Block.ok.part holds22_31 0 2282 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_29 2514 1499) (Block.part data22_30 0 2470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 2514 1499 (by decide +kernel)) (Block.ok.part holds22_30 0 2470 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_28 2713 1300) (Block.part data22_29 0 2514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 2713 1300 (by decide +kernel)) (Block.ok.part holds22_29 0 2514 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_27 2968 1045) (Block.part data22_28 0 2713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 2968 1045 (by decide +kernel)) (Block.ok.part holds22_28 0 2713 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_26 3384 629) (Block.part data22_27 0 2968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 3384 629 (by decide +kernel)) (Block.ok.part holds22_27 0 2968 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_25 3771 242) (Block.part data22_26 0 3384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 3771 242 (by decide +kernel)) (Block.ok.part holds22_26 0 3384 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_24 3896 117) (Block.part data22_25 0 3771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 3896 117 (by decide +kernel)) (Block.ok.part holds22_25 0 3771 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part data22_23 3961 53) (Block.part data22_24 0 3896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 3961 53 (by decide +kernel)) (Block.ok.part holds22_24 0 3896 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.part data22_23 187 3774)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_23 187 3774 (by decide +kernel))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_22 548 3465) (Block.part data22_23 0 187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 548 3465 (by decide +kernel)) (Block.ok.part holds22_23 0 187 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_21 1057 2956) (Block.part data22_22 0 548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 1057 2956 (by decide +kernel)) (Block.ok.part holds22_22 0 548 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_20 1740 2273) (Block.part data22_21 0 1057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 1740 2273 (by decide +kernel)) (Block.ok.part holds22_21 0 1057 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_19 2326 1687) (Block.part data22_20 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2326 1687 (by decide +kernel)) (Block.ok.part holds22_20 0 1740 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_18 3043 970) (Block.part data22_19 0 2326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 3043 970 (by decide +kernel)) (Block.ok.part holds22_19 0 2326 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_17 3778 235) (Block.part data22_18 0 3043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 3778 235 (by decide +kernel)) (Block.ok.part holds22_18 0 3043 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.part data22_17 698 3080)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_17 698 3080 (by decide +kernel))
