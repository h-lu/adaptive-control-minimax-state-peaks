module

public import PeakReview.Proofs.Edge16S026.Part00041

/-! Terminal root 16. The kernel checks every transition on 166,997 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_51 1427 2575) (Block.part data21_52 0 1187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 1427 2575 (by decide +kernel)) (Block.ok.part holds21_52 0 1187 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_50 1656 2347) (Block.part data21_51 0 1427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 1656 2347 (by decide +kernel)) (Block.ok.part holds21_51 0 1427 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_49 1843 2159) (Block.part data21_50 0 1656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 1843 2159 (by decide +kernel)) (Block.ok.part holds21_50 0 1656 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_48 2162 1840) (Block.part data21_49 0 1843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 2162 1840 (by decide +kernel)) (Block.ok.part holds21_49 0 1843 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_47 2703 1300) (Block.part data21_48 0 2162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 2703 1300 (by decide +kernel)) (Block.ok.part holds21_48 0 2162 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_46 3027 975) (Block.part data21_47 0 2703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 3027 975 (by decide +kernel)) (Block.ok.part holds21_47 0 2703 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_45 3265 737) (Block.part data21_46 0 3027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 3265 737 (by decide +kernel)) (Block.ok.part holds21_46 0 3027 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_44 3453 550) (Block.part data21_45 0 3265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 3453 550 (by decide +kernel)) (Block.ok.part holds21_45 0 3265 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_43 3493 509) (Block.part data21_44 0 3453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 3493 509 (by decide +kernel)) (Block.ok.part holds21_44 0 3453 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_42 3451 551) (Block.part data21_43 0 3493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 3451 551 (by decide +kernel)) (Block.ok.part holds21_43 0 3493 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_41 3488 515) (Block.part data21_42 0 3451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 3488 515 (by decide +kernel)) (Block.ok.part holds21_42 0 3451 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_40 3485 517) (Block.part data21_41 0 3488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 3485 517 (by decide +kernel)) (Block.ok.part holds21_41 0 3488 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_39 3633 369) (Block.part data21_40 0 3485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 3633 369 (by decide +kernel)) (Block.ok.part holds21_40 0 3485 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_38 3682 321) (Block.part data21_39 0 3633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 3682 321 (by decide +kernel)) (Block.ok.part holds21_39 0 3633 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_37 3639 363) (Block.part data21_38 0 3682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 3639 363 (by decide +kernel)) (Block.ok.part holds21_38 0 3682 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_36 3686 316) (Block.part data21_37 0 3639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 3686 316 (by decide +kernel)) (Block.ok.part holds21_37 0 3639 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_35 3761 242) (Block.part data21_36 0 3686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 3761 242 (by decide +kernel)) (Block.ok.part holds21_36 0 3686 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_34 3803 199) (Block.part data21_35 0 3761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 3803 199 (by decide +kernel)) (Block.ok.part holds21_35 0 3761 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_33 3864 138) (Block.part data21_34 0 3803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 3864 138 (by decide +kernel)) (Block.ok.part holds21_34 0 3803 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_32 3882 121) (Block.part data21_33 0 3864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 3882 121 (by decide +kernel)) (Block.ok.part holds21_33 0 3864 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_31 3908 94) (Block.part data21_32 0 3882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 3908 94 (by decide +kernel)) (Block.ok.part holds21_32 0 3882 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.part data21_31 17 3891)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_31 17 3891 (by decide +kernel))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_30 126 3876) (Block.part data21_31 0 17))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 126 3876 (by decide +kernel)) (Block.ok.part holds21_31 0 17 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_29 237 3766) (Block.part data21_30 0 126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 237 3766 (by decide +kernel)) (Block.ok.part holds21_30 0 126 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_28 358 3644) (Block.part data21_29 0 237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 358 3644 (by decide +kernel)) (Block.ok.part holds21_29 0 237 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_27 518 3484) (Block.part data21_28 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 518 3484 (by decide +kernel)) (Block.ok.part holds21_28 0 358 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_26 774 3229) (Block.part data21_27 0 518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 774 3229 (by decide +kernel)) (Block.ok.part holds21_27 0 518 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_25 1141 2861) (Block.part data21_26 0 774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1141 2861 (by decide +kernel)) (Block.ok.part holds21_26 0 774 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_24 1441 2561) (Block.part data21_25 0 1141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 1441 2561 (by decide +kernel)) (Block.ok.part holds21_25 0 1141 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_23 1758 2245) (Block.part data21_24 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 1758 2245 (by decide +kernel)) (Block.ok.part holds21_24 0 1441 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_22 2140 1862) (Block.part data21_23 0 1758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 2140 1862 (by decide +kernel)) (Block.ok.part holds21_23 0 1758 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_21 2495 1507) (Block.part data21_22 0 2140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 2495 1507 (by decide +kernel)) (Block.ok.part holds21_22 0 2140 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_20 2761 1242) (Block.part data21_21 0 2495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2761 1242 (by decide +kernel)) (Block.ok.part holds21_21 0 2495 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_19 3041 961) (Block.part data21_20 0 2761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 3041 961 (by decide +kernel)) (Block.ok.part holds21_20 0 2761 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_18 3454 548) (Block.part data21_19 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 3454 548 (by decide +kernel)) (Block.ok.part holds21_19 0 3041 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.part data21_18 76 3378)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_18 76 3378 (by decide +kernel))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_17 634 3369) (Block.part data21_18 0 76))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 634 3369 (by decide +kernel)) (Block.ok.part holds21_18 0 76 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_16 1147 2855) (Block.part data21_17 0 634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 1147 2855 (by decide +kernel)) (Block.ok.part holds21_17 0 634 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_15 1480 2522) (Block.part data21_16 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1480 2522 (by decide +kernel)) (Block.ok.part holds21_16 0 1147 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_14 1886 2117) (Block.part data21_15 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1886 2117 (by decide +kernel)) (Block.ok.part holds21_15 0 1480 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_13 2221 1781) (Block.part data21_14 0 1886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2221 1781 (by decide +kernel)) (Block.ok.part holds21_14 0 1886 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_12 2690 1312) (Block.part data21_13 0 2221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2690 1312 (by decide +kernel)) (Block.ok.part holds21_13 0 2221 (by decide +kernel)))
