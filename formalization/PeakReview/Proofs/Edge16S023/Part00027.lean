module

public import PeakReview.Proofs.Edge16S023.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,499 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_10 758 3258) (Block.part data23_11 0 783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 758 3258 (by decide +kernel)) (Block.ok.part holds23_11 0 783 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_9 677 3339) (Block.part data23_10 0 758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 677 3339 (by decide +kernel)) (Block.ok.part holds23_10 0 758 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_8 631 3385) (Block.part data23_9 0 677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 631 3385 (by decide +kernel)) (Block.ok.part holds23_9 0 677 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_7 550 3466) (Block.part data23_8 0 631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 550 3466 (by decide +kernel)) (Block.ok.part holds23_8 0 631 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_6 544 3471) (Block.part data23_7 0 550))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 544 3471 (by decide +kernel)) (Block.ok.part holds23_7 0 550 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_5 488 3528) (Block.part data23_6 0 544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 488 3528 (by decide +kernel)) (Block.ok.part holds23_6 0 544 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_4 462 3554) (Block.part data23_5 0 488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 462 3554 (by decide +kernel)) (Block.ok.part holds23_5 0 488 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_3 313 3703) (Block.part data23_4 0 462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 313 3703 (by decide +kernel)) (Block.ok.part holds23_4 0 462 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_2 222 3794) (Block.part data23_3 0 313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 222 3794 (by decide +kernel)) (Block.ok.part holds23_3 0 313 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_1 135 3881) (Block.part data23_2 0 222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 135 3881 (by decide +kernel)) (Block.ok.part holds23_2 0 222 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.add data23_0 (Block.part data23_1 0 135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds23_0 (Block.ok.part holds23_1 0 135 (by decide +kernel)))

theorem holds21_75 : Block.ok 16 data21_75 :=
  Block.pass (b := (Block.part data22_68 1408 2608)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_68 1408 2608 (by decide +kernel))

theorem holds21_74 : Block.ok 16 data21_74 :=
  Block.pass (b := (Block.add (Block.part data22_67 2572 1443) (Block.part data22_68 0 1408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_67 2572 1443 (by decide +kernel)) (Block.ok.part holds22_68 0 1408 (by decide +kernel)))

theorem holds21_73 : Block.ok 16 data21_73 :=
  Block.pass (b := (Block.add (Block.part data22_66 3551 465) (Block.part data22_67 0 2572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_66 3551 465 (by decide +kernel)) (Block.ok.part holds22_67 0 2572 (by decide +kernel)))

theorem holds21_72 : Block.ok 16 data21_72 :=
  Block.pass (b := (Block.part data22_66 433 3118)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_66 433 3118 (by decide +kernel))

theorem holds21_71 : Block.ok 16 data21_71 :=
  Block.pass (b := (Block.add (Block.part data22_65 1312 2703) (Block.part data22_66 0 433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_65 1312 2703 (by decide +kernel)) (Block.ok.part holds22_66 0 433 (by decide +kernel)))

theorem holds21_70 : Block.ok 16 data21_70 :=
  Block.pass (b := (Block.add (Block.part data22_64 2182 1834) (Block.part data22_65 0 1312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_64 2182 1834 (by decide +kernel)) (Block.ok.part holds22_65 0 1312 (by decide +kernel)))

theorem holds21_69 : Block.ok 16 data21_69 :=
  Block.pass (b := (Block.add (Block.part data22_63 2944 1071) (Block.part data22_64 0 2182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_63 2944 1071 (by decide +kernel)) (Block.ok.part holds22_64 0 2182 (by decide +kernel)))

theorem holds21_68 : Block.ok 16 data21_68 :=
  Block.pass (b := (Block.add (Block.part data22_62 3627 388) (Block.part data22_63 0 2944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_62 3627 388 (by decide +kernel)) (Block.ok.part holds22_63 0 2944 (by decide +kernel)))

theorem holds21_67 : Block.ok 16 data21_67 :=
  Block.pass (b := (Block.part data22_62 256 3371)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_62 256 3371 (by decide +kernel))

theorem holds21_66 : Block.ok 16 data21_66 :=
  Block.pass (b := (Block.add (Block.part data22_61 813 3203) (Block.part data22_62 0 256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_61 813 3203 (by decide +kernel)) (Block.ok.part holds22_62 0 256 (by decide +kernel)))

theorem holds21_65 : Block.ok 16 data21_65 :=
  Block.pass (b := (Block.add (Block.part data22_60 1369 2646) (Block.part data22_61 0 813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_60 1369 2646 (by decide +kernel)) (Block.ok.part holds22_61 0 813 (by decide +kernel)))

theorem holds21_64 : Block.ok 16 data21_64 :=
  Block.pass (b := (Block.add (Block.part data22_59 1819 2197) (Block.part data22_60 0 1369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_59 1819 2197 (by decide +kernel)) (Block.ok.part holds22_60 0 1369 (by decide +kernel)))

theorem holds21_63 : Block.ok 16 data21_63 :=
  Block.pass (b := (Block.add (Block.part data22_58 2370 1645) (Block.part data22_59 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_58 2370 1645 (by decide +kernel)) (Block.ok.part holds22_59 0 1819 (by decide +kernel)))

theorem holds21_62 : Block.ok 16 data21_62 :=
  Block.pass (b := (Block.add (Block.part data22_57 2814 1202) (Block.part data22_58 0 2370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_57 2814 1202 (by decide +kernel)) (Block.ok.part holds22_58 0 2370 (by decide +kernel)))

theorem holds21_61 : Block.ok 16 data21_61 :=
  Block.pass (b := (Block.add (Block.part data22_56 3237 778) (Block.part data22_57 0 2814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_56 3237 778 (by decide +kernel)) (Block.ok.part holds22_57 0 2814 (by decide +kernel)))

theorem holds21_60 : Block.ok 16 data21_60 :=
  Block.pass (b := (Block.add (Block.part data22_55 3584 431) (Block.part data22_56 0 3237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_55 3584 431 (by decide +kernel)) (Block.ok.part holds22_56 0 3237 (by decide +kernel)))

theorem holds21_59 : Block.ok 16 data21_59 :=
  Block.pass (b := (Block.part data22_55 83 3501)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_55 83 3501 (by decide +kernel))

theorem holds21_58 : Block.ok 16 data21_58 :=
  Block.pass (b := (Block.add (Block.part data22_54 802 3214) (Block.part data22_55 0 83))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_54 802 3214 (by decide +kernel)) (Block.ok.part holds22_55 0 83 (by decide +kernel)))

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.add (Block.part data22_53 1567 2448) (Block.part data22_54 0 802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_53 1567 2448 (by decide +kernel)) (Block.ok.part holds22_54 0 802 (by decide +kernel)))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.add (Block.part data22_52 2170 1846) (Block.part data22_53 0 1567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_52 2170 1846 (by decide +kernel)) (Block.ok.part holds22_53 0 1567 (by decide +kernel)))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part data22_51 2567 1448) (Block.part data22_52 0 2170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_51 2567 1448 (by decide +kernel)) (Block.ok.part holds22_52 0 2170 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part data22_50 2950 1065) (Block.part data22_51 0 2567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 2950 1065 (by decide +kernel)) (Block.ok.part holds22_51 0 2567 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_49 3277 739) (Block.part data22_50 0 2950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 3277 739 (by decide +kernel)) (Block.ok.part holds22_50 0 2950 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_48 3539 476) (Block.part data22_49 0 3277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 3539 476 (by decide +kernel)) (Block.ok.part holds22_49 0 3277 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_47 3742 274) (Block.part data22_48 0 3539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 3742 274 (by decide +kernel)) (Block.ok.part holds22_48 0 3539 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_46 3957 58) (Block.part data22_47 0 3742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 3957 58 (by decide +kernel)) (Block.ok.part holds22_47 0 3742 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.part data22_46 189 3768)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_46 189 3768 (by decide +kernel))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_45 445 3571) (Block.part data22_46 0 189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 445 3571 (by decide +kernel)) (Block.ok.part holds22_46 0 189 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_44 684 3331) (Block.part data22_45 0 445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 684 3331 (by decide +kernel)) (Block.ok.part holds22_45 0 445 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_43 952 3063) (Block.part data22_44 0 684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 952 3063 (by decide +kernel)) (Block.ok.part holds22_44 0 684 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_42 1223 2793) (Block.part data22_43 0 952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 1223 2793 (by decide +kernel)) (Block.ok.part holds22_43 0 952 (by decide +kernel)))
