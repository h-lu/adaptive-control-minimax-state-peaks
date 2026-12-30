module

public import PeakReview.Proofs.Press8.Part00139

/-! Terminal root 8. The kernel checks every transition on 147,379 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds37_62 : Block.ok 8 data37_62 :=
  Block.pass (b := (Block.add (Block.part data38_62 3201 872) (Block.part data38_63 0 3003))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_62 3201 872 (by decide +kernel)) (Block.ok.part holds38_63 0 3003 (by decide +kernel)))

theorem holds37_61 : Block.ok 8 data37_61 :=
  Block.pass (b := (Block.add (Block.part data38_61 3554 518) (Block.part data38_62 0 3201))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_61 3554 518 (by decide +kernel)) (Block.ok.part holds38_62 0 3201 (by decide +kernel)))

theorem holds37_60 : Block.ok 8 data37_60 :=
  Block.pass (b := (Block.add (Block.part data38_60 3741 332) (Block.part data38_61 0 3554))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_60 3741 332 (by decide +kernel)) (Block.ok.part holds38_61 0 3554 (by decide +kernel)))

theorem holds37_59 : Block.ok 8 data37_59 :=
  Block.pass (b := (Block.add (Block.part data38_59 3971 102) (Block.part data38_60 0 3741))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_59 3971 102 (by decide +kernel)) (Block.ok.part holds38_60 0 3741 (by decide +kernel)))

theorem holds37_58 : Block.ok 8 data37_58 :=
  Block.pass (b := (Block.add (Block.part data38_58 4032 40) (Block.part data38_59 0 3971))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_58 4032 40 (by decide +kernel)) (Block.ok.part holds38_59 0 3971 (by decide +kernel)))

theorem holds37_57 : Block.ok 8 data37_57 :=
  Block.pass (b := (Block.add (Block.part data38_57 4070 3) (Block.part data38_58 0 4032))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_57 4070 3 (by decide +kernel)) (Block.ok.part holds38_58 0 4032 (by decide +kernel)))

theorem holds37_56 : Block.ok 8 data37_56 :=
  Block.pass (b := (Block.part data38_57 191 3879)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_57 191 3879 (by decide +kernel))

theorem holds37_55 : Block.ok 8 data37_55 :=
  Block.pass (b := (Block.add (Block.part data38_56 360 3712) (Block.part data38_57 0 191))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_56 360 3712 (by decide +kernel)) (Block.ok.part holds38_57 0 191 (by decide +kernel)))

theorem holds37_54 : Block.ok 8 data37_54 :=
  Block.pass (b := (Block.add (Block.part data38_55 394 3679) (Block.part data38_56 0 360))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_55 394 3679 (by decide +kernel)) (Block.ok.part holds38_56 0 360 (by decide +kernel)))

theorem holds37_53 : Block.ok 8 data37_53 :=
  Block.pass (b := (Block.add (Block.part data38_54 473 3600) (Block.part data38_55 0 394))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_54 473 3600 (by decide +kernel)) (Block.ok.part holds38_55 0 394 (by decide +kernel)))

theorem holds37_52 : Block.ok 8 data37_52 :=
  Block.pass (b := (Block.add (Block.part data38_53 510 3562) (Block.part data38_54 0 473))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_53 510 3562 (by decide +kernel)) (Block.ok.part holds38_54 0 473 (by decide +kernel)))

theorem holds37_51 : Block.ok 8 data37_51 :=
  Block.pass (b := (Block.add (Block.part data38_52 430 3643) (Block.part data38_53 0 510))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_52 430 3643 (by decide +kernel)) (Block.ok.part holds38_53 0 510 (by decide +kernel)))

theorem holds37_50 : Block.ok 8 data37_50 :=
  Block.pass (b := (Block.add (Block.part data38_51 283 3790) (Block.part data38_52 0 430))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_51 283 3790 (by decide +kernel)) (Block.ok.part holds38_52 0 430 (by decide +kernel)))

theorem holds37_49 : Block.ok 8 data37_49 :=
  Block.pass (b := (Block.add (Block.part data38_50 42 4030) (Block.part data38_51 0 283))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_50 42 4030 (by decide +kernel)) (Block.ok.part holds38_51 0 283 (by decide +kernel)))

theorem holds37_48 : Block.ok 8 data37_48 :=
  Block.pass (b := (Block.add (Block.part data38_48 3933 139) (Block.add data38_49 (Block.part data38_50 0 42)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_48 3933 139 (by decide +kernel)) (Block.ok.add holds38_49 (Block.ok.part holds38_50 0 42 (by decide +kernel))))

theorem holds37_47 : Block.ok 8 data37_47 :=
  Block.pass (b := (Block.add (Block.part data38_47 3818 255) (Block.part data38_48 0 3933))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_47 3818 255 (by decide +kernel)) (Block.ok.part holds38_48 0 3933 (by decide +kernel)))

theorem holds37_46 : Block.ok 8 data37_46 :=
  Block.pass (b := (Block.add (Block.part data38_46 3554 519) (Block.part data38_47 0 3818))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_46 3554 519 (by decide +kernel)) (Block.ok.part holds38_47 0 3818 (by decide +kernel)))

theorem holds37_45 : Block.ok 8 data37_45 :=
  Block.pass (b := (Block.add (Block.part data38_45 3363 709) (Block.part data38_46 0 3554))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_45 3363 709 (by decide +kernel)) (Block.ok.part holds38_46 0 3554 (by decide +kernel)))

theorem holds37_44 : Block.ok 8 data37_44 :=
  Block.pass (b := (Block.add (Block.part data38_44 3112 961) (Block.part data38_45 0 3363))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_44 3112 961 (by decide +kernel)) (Block.ok.part holds38_45 0 3363 (by decide +kernel)))

theorem holds37_43 : Block.ok 8 data37_43 :=
  Block.pass (b := (Block.add (Block.part data38_43 3075 997) (Block.part data38_44 0 3112))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_43 3075 997 (by decide +kernel)) (Block.ok.part holds38_44 0 3112 (by decide +kernel)))

theorem holds37_42 : Block.ok 8 data37_42 :=
  Block.pass (b := (Block.add (Block.part data38_42 3156 917) (Block.part data38_43 0 3075))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_42 3156 917 (by decide +kernel)) (Block.ok.part holds38_43 0 3075 (by decide +kernel)))

theorem holds37_41 : Block.ok 8 data37_41 :=
  Block.pass (b := (Block.add (Block.part data38_41 3136 937) (Block.part data38_42 0 3156))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_41 3136 937 (by decide +kernel)) (Block.ok.part holds38_42 0 3156 (by decide +kernel)))

theorem holds37_40 : Block.ok 8 data37_40 :=
  Block.pass (b := (Block.add (Block.part data38_40 2988 1084) (Block.part data38_41 0 3136))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_40 2988 1084 (by decide +kernel)) (Block.ok.part holds38_41 0 3136 (by decide +kernel)))

theorem holds37_39 : Block.ok 8 data37_39 :=
  Block.pass (b := (Block.add (Block.part data38_39 2962 1111) (Block.part data38_40 0 2988))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_39 2962 1111 (by decide +kernel)) (Block.ok.part holds38_40 0 2988 (by decide +kernel)))

theorem holds37_38 : Block.ok 8 data37_38 :=
  Block.pass (b := (Block.add (Block.part data38_38 2978 1094) (Block.part data38_39 0 2962))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_38 2978 1094 (by decide +kernel)) (Block.ok.part holds38_39 0 2962 (by decide +kernel)))

theorem holds37_37 : Block.ok 8 data37_37 :=
  Block.pass (b := (Block.add (Block.part data38_37 3052 1021) (Block.part data38_38 0 2978))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_37 3052 1021 (by decide +kernel)) (Block.ok.part holds38_38 0 2978 (by decide +kernel)))

theorem holds37_36 : Block.ok 8 data37_36 :=
  Block.pass (b := (Block.add (Block.part data38_36 3311 762) (Block.part data38_37 0 3052))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_36 3311 762 (by decide +kernel)) (Block.ok.part holds38_37 0 3052 (by decide +kernel)))

theorem holds37_35 : Block.ok 8 data37_35 :=
  Block.pass (b := (Block.add (Block.part data38_35 3504 568) (Block.part data38_36 0 3311))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_35 3504 568 (by decide +kernel)) (Block.ok.part holds38_36 0 3311 (by decide +kernel)))

theorem holds37_34 : Block.ok 8 data37_34 :=
  Block.pass (b := (Block.add (Block.part data38_34 3607 466) (Block.part data38_35 0 3504))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_34 3607 466 (by decide +kernel)) (Block.ok.part holds38_35 0 3504 (by decide +kernel)))

theorem holds37_33 : Block.ok 8 data37_33 :=
  Block.pass (b := (Block.add (Block.part data38_33 3702 370) (Block.part data38_34 0 3607))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_33 3702 370 (by decide +kernel)) (Block.ok.part holds38_34 0 3607 (by decide +kernel)))

theorem holds37_32 : Block.ok 8 data37_32 :=
  Block.pass (b := (Block.add (Block.part data38_32 3754 319) (Block.part data38_33 0 3702))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_32 3754 319 (by decide +kernel)) (Block.ok.part holds38_33 0 3702 (by decide +kernel)))

theorem holds37_31 : Block.ok 8 data37_31 :=
  Block.pass (b := (Block.add (Block.part data38_31 3700 373) (Block.part data38_32 0 3754))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_31 3700 373 (by decide +kernel)) (Block.ok.part holds38_32 0 3754 (by decide +kernel)))

theorem holds37_30 : Block.ok 8 data37_30 :=
  Block.pass (b := (Block.add (Block.part data38_30 3700 372) (Block.part data38_31 0 3700))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_30 3700 372 (by decide +kernel)) (Block.ok.part holds38_31 0 3700 (by decide +kernel)))

theorem holds37_29 : Block.ok 8 data37_29 :=
  Block.pass (b := (Block.add (Block.part data38_29 3789 284) (Block.part data38_30 0 3700))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_29 3789 284 (by decide +kernel)) (Block.ok.part holds38_30 0 3700 (by decide +kernel)))

theorem holds37_28 : Block.ok 8 data37_28 :=
  Block.pass (b := (Block.add (Block.part data38_28 3790 282) (Block.part data38_29 0 3789))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_28 3790 282 (by decide +kernel)) (Block.ok.part holds38_29 0 3789 (by decide +kernel)))

theorem holds37_27 : Block.ok 8 data37_27 :=
  Block.pass (b := (Block.add (Block.part data38_27 3643 430) (Block.part data38_28 0 3790))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_27 3643 430 (by decide +kernel)) (Block.ok.part holds38_28 0 3790 (by decide +kernel)))
