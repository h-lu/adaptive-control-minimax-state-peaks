module

public import PeakReview.Proofs.Edge16S080.Part00041

/-! Terminal root 16. The kernel checks every transition on 168,757 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S080
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_60 1259 2753) (Block.part data20_61 0 944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_60 1259 2753 (by decide +kernel)) (Block.ok.part holds20_61 0 944 (by decide +kernel)))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_59 1541 2471) (Block.part data20_60 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 1541 2471 (by decide +kernel)) (Block.ok.part holds20_60 0 1259 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_58 1560 2452) (Block.part data20_59 0 1541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 1560 2452 (by decide +kernel)) (Block.ok.part holds20_59 0 1541 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_57 1499 2512) (Block.part data20_58 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 1499 2512 (by decide +kernel)) (Block.ok.part holds20_58 0 1560 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_56 1511 2501) (Block.part data20_57 0 1499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 1511 2501 (by decide +kernel)) (Block.ok.part holds20_57 0 1499 (by decide +kernel)))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_55 1445 2567) (Block.part data20_56 0 1511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 1445 2567 (by decide +kernel)) (Block.ok.part holds20_56 0 1511 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_54 1426 2586) (Block.part data20_55 0 1445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 1426 2586 (by decide +kernel)) (Block.ok.part holds20_55 0 1445 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_53 1420 2592) (Block.part data20_54 0 1426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 1420 2592 (by decide +kernel)) (Block.ok.part holds20_54 0 1426 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_52 1353 2659) (Block.part data20_53 0 1420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 1353 2659 (by decide +kernel)) (Block.ok.part holds20_53 0 1420 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_51 1258 2753) (Block.part data20_52 0 1353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 1258 2753 (by decide +kernel)) (Block.ok.part holds20_52 0 1353 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_50 1016 2996) (Block.part data20_51 0 1258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 1016 2996 (by decide +kernel)) (Block.ok.part holds20_51 0 1258 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_49 740 3272) (Block.part data20_50 0 1016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 740 3272 (by decide +kernel)) (Block.ok.part holds20_50 0 1016 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_48 584 3428) (Block.part data20_49 0 740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 584 3428 (by decide +kernel)) (Block.ok.part holds20_49 0 740 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_47 417 3595) (Block.part data20_48 0 584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 417 3595 (by decide +kernel)) (Block.ok.part holds20_48 0 584 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_46 256 3756) (Block.part data20_47 0 417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 256 3756 (by decide +kernel)) (Block.ok.part holds20_47 0 417 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_45 155 3856) (Block.part data20_46 0 256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 155 3856 (by decide +kernel)) (Block.ok.part holds20_46 0 256 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_44 55 3957) (Block.part data20_45 0 155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 55 3957 (by decide +kernel)) (Block.ok.part holds20_45 0 155 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_43 59 3953) (Block.part data20_44 0 55))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 59 3953 (by decide +kernel)) (Block.ok.part holds20_44 0 55 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_42 51 3961) (Block.part data20_43 0 59))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 51 3961 (by decide +kernel)) (Block.ok.part holds20_43 0 59 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_41 14 3998) (Block.part data20_42 0 51))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 14 3998 (by decide +kernel)) (Block.ok.part holds20_42 0 51 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_39 3912 100) (Block.add data20_40 (Block.part data20_41 0 14)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 3912 100 (by decide +kernel)) (Block.ok.add holds20_40 (Block.ok.part holds20_41 0 14 (by decide +kernel))))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_38 3788 224) (Block.part data20_39 0 3912))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 3788 224 (by decide +kernel)) (Block.ok.part holds20_39 0 3912 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_37 3692 320) (Block.part data20_38 0 3788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 3692 320 (by decide +kernel)) (Block.ok.part holds20_38 0 3788 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_36 3579 433) (Block.part data20_37 0 3692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 3579 433 (by decide +kernel)) (Block.ok.part holds20_37 0 3692 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_35 3402 610) (Block.part data20_36 0 3579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 3402 610 (by decide +kernel)) (Block.ok.part holds20_36 0 3579 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_34 3258 753) (Block.part data20_35 0 3402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 3258 753 (by decide +kernel)) (Block.ok.part holds20_35 0 3402 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_33 3140 872) (Block.part data20_34 0 3258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 3140 872 (by decide +kernel)) (Block.ok.part holds20_34 0 3258 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_32 3100 912) (Block.part data20_33 0 3140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 3100 912 (by decide +kernel)) (Block.ok.part holds20_33 0 3140 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_31 3049 963) (Block.part data20_32 0 3100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 3049 963 (by decide +kernel)) (Block.ok.part holds20_32 0 3100 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_30 3063 949) (Block.part data20_31 0 3049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 3063 949 (by decide +kernel)) (Block.ok.part holds20_31 0 3049 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_29 3030 982) (Block.part data20_30 0 3063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 3030 982 (by decide +kernel)) (Block.ok.part holds20_30 0 3063 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_28 3134 877) (Block.part data20_29 0 3030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 3134 877 (by decide +kernel)) (Block.ok.part holds20_29 0 3030 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_27 3108 904) (Block.part data20_28 0 3134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 3108 904 (by decide +kernel)) (Block.ok.part holds20_28 0 3134 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_26 3058 954) (Block.part data20_27 0 3108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 3058 954 (by decide +kernel)) (Block.ok.part holds20_27 0 3108 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_25 3074 938) (Block.part data20_26 0 3058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 3074 938 (by decide +kernel)) (Block.ok.part holds20_26 0 3058 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_24 3110 902) (Block.part data20_25 0 3074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 3110 902 (by decide +kernel)) (Block.ok.part holds20_25 0 3074 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_23 3060 952) (Block.part data20_24 0 3110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3060 952 (by decide +kernel)) (Block.ok.part holds20_24 0 3110 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_22 3031 980) (Block.part data20_23 0 3060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3031 980 (by decide +kernel)) (Block.ok.part holds20_23 0 3060 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_21 3067 945) (Block.part data20_22 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 3067 945 (by decide +kernel)) (Block.ok.part holds20_22 0 3031 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_20 3149 863) (Block.part data20_21 0 3067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3149 863 (by decide +kernel)) (Block.ok.part holds20_21 0 3067 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_19 3316 696) (Block.part data20_20 0 3149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 3316 696 (by decide +kernel)) (Block.ok.part holds20_20 0 3149 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_18 3437 575) (Block.part data20_19 0 3316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3437 575 (by decide +kernel)) (Block.ok.part holds20_19 0 3316 (by decide +kernel)))
