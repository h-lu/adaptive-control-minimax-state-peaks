module

public import PeakReview.Proofs.Press22.Part00020

/-! Terminal root 22. The kernel checks every transition on 146,983 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds36_1 : Block.ok 22 data36_1 :=
  Block.pass (b := (Block.add (Block.part data37_0 2501 1505) (Block.part data37_1 0 1382))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_0 2501 1505 (by decide +kernel)) (Block.ok.part holds37_1 0 1382 (by decide +kernel)))

theorem holds36_0 : Block.ok 22 data36_0 :=
  Block.pass (b := (Block.part data37_0 0 2501)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_0 0 2501 (by decide +kernel))

theorem holds35_57 : Block.ok 22 data35_57 :=
  Block.pass (b := (Block.part data36_49 715 3311)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_49 715 3311 (by decide +kernel))

theorem holds35_56 : Block.ok 22 data35_56 :=
  Block.pass (b := (Block.add (Block.part data36_48 1081 2945) (Block.part data36_49 0 715))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_48 1081 2945 (by decide +kernel)) (Block.ok.part holds36_49 0 715 (by decide +kernel)))

theorem holds35_55 : Block.ok 22 data35_55 :=
  Block.pass (b := (Block.add (Block.part data36_47 1256 2770) (Block.part data36_48 0 1081))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_47 1256 2770 (by decide +kernel)) (Block.ok.part holds36_48 0 1081 (by decide +kernel)))

theorem holds35_54 : Block.ok 22 data35_54 :=
  Block.pass (b := (Block.add (Block.part data36_46 1688 2337) (Block.part data36_47 0 1256))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_46 1688 2337 (by decide +kernel)) (Block.ok.part holds36_47 0 1256 (by decide +kernel)))

theorem holds35_53 : Block.ok 22 data35_53 :=
  Block.pass (b := (Block.add (Block.part data36_45 2162 1864) (Block.part data36_46 0 1688))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_45 2162 1864 (by decide +kernel)) (Block.ok.part holds36_46 0 1688 (by decide +kernel)))

theorem holds35_52 : Block.ok 22 data35_52 :=
  Block.pass (b := (Block.add (Block.part data36_44 2456 1570) (Block.part data36_45 0 2162))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_44 2456 1570 (by decide +kernel)) (Block.ok.part holds36_45 0 2162 (by decide +kernel)))

theorem holds35_51 : Block.ok 22 data35_51 :=
  Block.pass (b := (Block.add (Block.part data36_43 2512 1514) (Block.part data36_44 0 2456))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_43 2512 1514 (by decide +kernel)) (Block.ok.part holds36_44 0 2456 (by decide +kernel)))

theorem holds35_50 : Block.ok 22 data35_50 :=
  Block.pass (b := (Block.add (Block.part data36_42 2741 1284) (Block.part data36_43 0 2512))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_42 2741 1284 (by decide +kernel)) (Block.ok.part holds36_43 0 2512 (by decide +kernel)))

theorem holds35_49 : Block.ok 22 data35_49 :=
  Block.pass (b := (Block.add (Block.part data36_41 3038 988) (Block.part data36_42 0 2741))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_41 3038 988 (by decide +kernel)) (Block.ok.part holds36_42 0 2741 (by decide +kernel)))

theorem holds35_48 : Block.ok 22 data35_48 :=
  Block.pass (b := (Block.add (Block.part data36_40 3449 577) (Block.part data36_41 0 3038))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_40 3449 577 (by decide +kernel)) (Block.ok.part holds36_41 0 3038 (by decide +kernel)))

theorem holds35_47 : Block.ok 22 data35_47 :=
  Block.pass (b := (Block.add (Block.part data36_39 3855 170) (Block.part data36_40 0 3449))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_39 3855 170 (by decide +kernel)) (Block.ok.part holds36_40 0 3449 (by decide +kernel)))

theorem holds35_46 : Block.ok 22 data35_46 :=
  Block.pass (b := (Block.part data36_39 413 3442)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_39 413 3442 (by decide +kernel))

theorem holds35_45 : Block.ok 22 data35_45 :=
  Block.pass (b := (Block.add (Block.part data36_38 1638 2388) (Block.part data36_39 0 413))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_38 1638 2388 (by decide +kernel)) (Block.ok.part holds36_39 0 413 (by decide +kernel)))

theorem holds35_44 : Block.ok 22 data35_44 :=
  Block.pass (b := (Block.add (Block.part data36_37 3061 965) (Block.part data36_38 0 1638))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_37 3061 965 (by decide +kernel)) (Block.ok.part holds36_38 0 1638 (by decide +kernel)))

theorem holds35_43 : Block.ok 22 data35_43 :=
  Block.pass (b := (Block.part data36_37 401 2660)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_37 401 2660 (by decide +kernel))

theorem holds35_42 : Block.ok 22 data35_42 :=
  Block.pass (b := (Block.add (Block.part data36_36 1433 2593) (Block.part data36_37 0 401))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_36 1433 2593 (by decide +kernel)) (Block.ok.part holds36_37 0 401 (by decide +kernel)))

theorem holds35_41 : Block.ok 22 data35_41 :=
  Block.pass (b := (Block.add (Block.part data36_35 2405 1620) (Block.part data36_36 0 1433))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_35 2405 1620 (by decide +kernel)) (Block.ok.part holds36_36 0 1433 (by decide +kernel)))

theorem holds35_40 : Block.ok 22 data35_40 :=
  Block.pass (b := (Block.add (Block.part data36_34 3405 621) (Block.part data36_35 0 2405))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_34 3405 621 (by decide +kernel)) (Block.ok.part holds36_35 0 2405 (by decide +kernel)))

theorem holds35_39 : Block.ok 22 data35_39 :=
  Block.pass (b := (Block.part data36_34 500 2905)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_34 500 2905 (by decide +kernel))

theorem holds35_38 : Block.ok 22 data35_38 :=
  Block.pass (b := (Block.add (Block.part data36_33 1571 2455) (Block.part data36_34 0 500))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_33 1571 2455 (by decide +kernel)) (Block.ok.part holds36_34 0 500 (by decide +kernel)))

theorem holds35_37 : Block.ok 22 data35_37 :=
  Block.pass (b := (Block.add (Block.part data36_32 2832 1193) (Block.part data36_33 0 1571))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_32 2832 1193 (by decide +kernel)) (Block.ok.part holds36_33 0 1571 (by decide +kernel)))

theorem holds35_36 : Block.ok 22 data35_36 :=
  Block.pass (b := (Block.add (Block.part data36_31 3551 475) (Block.part data36_32 0 2832))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_31 3551 475 (by decide +kernel)) (Block.ok.part holds36_32 0 2832 (by decide +kernel)))

theorem holds35_35 : Block.ok 22 data35_35 :=
  Block.pass (b := (Block.part data36_31 83 3468)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_31 83 3468 (by decide +kernel))

theorem holds35_34 : Block.ok 22 data35_34 :=
  Block.pass (b := (Block.add (Block.part data36_30 602 3424) (Block.part data36_31 0 83))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_30 602 3424 (by decide +kernel)) (Block.ok.part holds36_31 0 83 (by decide +kernel)))

theorem holds35_33 : Block.ok 22 data35_33 :=
  Block.pass (b := (Block.add (Block.part data36_29 927 3099) (Block.part data36_30 0 602))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_29 927 3099 (by decide +kernel)) (Block.ok.part holds36_30 0 602 (by decide +kernel)))

theorem holds35_32 : Block.ok 22 data35_32 :=
  Block.pass (b := (Block.add (Block.part data36_28 1137 2888) (Block.part data36_29 0 927))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_28 1137 2888 (by decide +kernel)) (Block.ok.part holds36_29 0 927 (by decide +kernel)))

theorem holds35_31 : Block.ok 22 data35_31 :=
  Block.pass (b := (Block.add (Block.part data36_27 1316 2710) (Block.part data36_28 0 1137))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_27 1316 2710 (by decide +kernel)) (Block.ok.part holds36_28 0 1137 (by decide +kernel)))

theorem holds35_30 : Block.ok 22 data35_30 :=
  Block.pass (b := (Block.add (Block.part data36_26 1855 2171) (Block.part data36_27 0 1316))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_26 1855 2171 (by decide +kernel)) (Block.ok.part holds36_27 0 1316 (by decide +kernel)))

theorem holds35_29 : Block.ok 22 data35_29 :=
  Block.pass (b := (Block.add (Block.part data36_25 2337 1688) (Block.part data36_26 0 1855))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_25 2337 1688 (by decide +kernel)) (Block.ok.part holds36_26 0 1855 (by decide +kernel)))

theorem holds35_28 : Block.ok 22 data35_28 :=
  Block.pass (b := (Block.add (Block.part data36_24 2985 1041) (Block.part data36_25 0 2337))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_24 2985 1041 (by decide +kernel)) (Block.ok.part holds36_25 0 2337 (by decide +kernel)))

theorem holds35_27 : Block.ok 22 data35_27 :=
  Block.pass (b := (Block.add (Block.part data36_23 3429 597) (Block.part data36_24 0 2985))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_23 3429 597 (by decide +kernel)) (Block.ok.part holds36_24 0 2985 (by decide +kernel)))

theorem holds35_26 : Block.ok 22 data35_26 :=
  Block.pass (b := (Block.add (Block.part data36_22 3886 140) (Block.part data36_23 0 3429))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_22 3886 140 (by decide +kernel)) (Block.ok.part holds36_23 0 3429 (by decide +kernel)))

theorem holds35_25 : Block.ok 22 data35_25 :=
  Block.pass (b := (Block.part data36_22 471 3415)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_22 471 3415 (by decide +kernel))

theorem holds35_24 : Block.ok 22 data35_24 :=
  Block.pass (b := (Block.add (Block.part data36_21 1036 2989) (Block.part data36_22 0 471))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_21 1036 2989 (by decide +kernel)) (Block.ok.part holds36_22 0 471 (by decide +kernel)))
