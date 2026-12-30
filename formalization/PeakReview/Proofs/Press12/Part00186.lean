module

public import PeakReview.Proofs.Press12.Part00180

/-! Terminal root 12. The kernel checks every transition on 146,590 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds32_64 : Block.ok 12 data32_64 :=
  Block.pass (b := (Block.add (Block.part data33_73 562 3525) (Block.part data33_74 0 1264))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_73 562 3525 (by decide +kernel)) (Block.ok.part holds33_74 0 1264 (by decide +kernel)))

theorem holds32_63 : Block.ok 12 data32_63 :=
  Block.pass (b := (Block.add (Block.part data33_71 3860 227) (Block.add data33_72 (Block.part data33_73 0 562)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_71 3860 227 (by decide +kernel)) (Block.ok.add holds33_72 (Block.ok.part holds33_73 0 562 (by decide +kernel))))

theorem holds32_62 : Block.ok 12 data32_62 :=
  Block.pass (b := (Block.add (Block.part data33_70 3202 885) (Block.part data33_71 0 3860))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_70 3202 885 (by decide +kernel)) (Block.ok.part holds33_71 0 3860 (by decide +kernel)))

theorem holds32_61 : Block.ok 12 data32_61 :=
  Block.pass (b := (Block.add (Block.part data33_69 2476 1611) (Block.part data33_70 0 3202))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_69 2476 1611 (by decide +kernel)) (Block.ok.part holds33_70 0 3202 (by decide +kernel)))

theorem holds32_60 : Block.ok 12 data32_60 :=
  Block.pass (b := (Block.add (Block.part data33_68 1786 2301) (Block.part data33_69 0 2476))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_68 1786 2301 (by decide +kernel)) (Block.ok.part holds33_69 0 2476 (by decide +kernel)))

theorem holds32_59 : Block.ok 12 data32_59 :=
  Block.pass (b := (Block.add (Block.part data33_67 1140 2947) (Block.part data33_68 0 1786))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_67 1140 2947 (by decide +kernel)) (Block.ok.part holds33_68 0 1786 (by decide +kernel)))

theorem holds32_58 : Block.ok 12 data32_58 :=
  Block.pass (b := (Block.add (Block.part data33_66 403 3684) (Block.part data33_67 0 1140))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_66 403 3684 (by decide +kernel)) (Block.ok.part holds33_67 0 1140 (by decide +kernel)))

theorem holds32_57 : Block.ok 12 data32_57 :=
  Block.pass (b := (Block.add (Block.part data33_64 3789 298) (Block.add data33_65 (Block.part data33_66 0 403)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_64 3789 298 (by decide +kernel)) (Block.ok.add holds33_65 (Block.ok.part holds33_66 0 403 (by decide +kernel))))

theorem holds32_56 : Block.ok 12 data32_56 :=
  Block.pass (b := (Block.add (Block.part data33_63 3172 915) (Block.part data33_64 0 3789))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_63 3172 915 (by decide +kernel)) (Block.ok.part holds33_64 0 3789 (by decide +kernel)))

theorem holds32_55 : Block.ok 12 data32_55 :=
  Block.pass (b := (Block.add (Block.part data33_62 2466 1621) (Block.part data33_63 0 3172))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_62 2466 1621 (by decide +kernel)) (Block.ok.part holds33_63 0 3172 (by decide +kernel)))

theorem holds32_54 : Block.ok 12 data32_54 :=
  Block.pass (b := (Block.add (Block.part data33_61 1975 2112) (Block.part data33_62 0 2466))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_61 1975 2112 (by decide +kernel)) (Block.ok.part holds33_62 0 2466 (by decide +kernel)))

theorem holds32_53 : Block.ok 12 data32_53 :=
  Block.pass (b := (Block.add (Block.part data33_60 1338 2749) (Block.part data33_61 0 1975))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_60 1338 2749 (by decide +kernel)) (Block.ok.part holds33_61 0 1975 (by decide +kernel)))

theorem holds32_52 : Block.ok 12 data32_52 :=
  Block.pass (b := (Block.add (Block.part data33_59 664 3423) (Block.part data33_60 0 1338))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_59 664 3423 (by decide +kernel)) (Block.ok.part holds33_60 0 1338 (by decide +kernel)))

theorem holds32_51 : Block.ok 12 data32_51 :=
  Block.pass (b := (Block.add (Block.part data33_58 165 3922) (Block.part data33_59 0 664))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_58 165 3922 (by decide +kernel)) (Block.ok.part holds33_59 0 664 (by decide +kernel)))

theorem holds32_50 : Block.ok 12 data32_50 :=
  Block.pass (b := (Block.add (Block.part data33_56 3839 248) (Block.add data33_57 (Block.part data33_58 0 165)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_56 3839 248 (by decide +kernel)) (Block.ok.add holds33_57 (Block.ok.part holds33_58 0 165 (by decide +kernel))))

theorem holds32_49 : Block.ok 12 data32_49 :=
  Block.pass (b := (Block.add (Block.part data33_55 3358 729) (Block.part data33_56 0 3839))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_55 3358 729 (by decide +kernel)) (Block.ok.part holds33_56 0 3839 (by decide +kernel)))

theorem holds32_48 : Block.ok 12 data32_48 :=
  Block.pass (b := (Block.add (Block.part data33_54 2843 1244) (Block.part data33_55 0 3358))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_54 2843 1244 (by decide +kernel)) (Block.ok.part holds33_55 0 3358 (by decide +kernel)))

theorem holds32_47 : Block.ok 12 data32_47 :=
  Block.pass (b := (Block.add (Block.part data33_53 2302 1785) (Block.part data33_54 0 2843))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_53 2302 1785 (by decide +kernel)) (Block.ok.part holds33_54 0 2843 (by decide +kernel)))

theorem holds32_46 : Block.ok 12 data32_46 :=
  Block.pass (b := (Block.add (Block.part data33_52 1517 2570) (Block.part data33_53 0 2302))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_52 1517 2570 (by decide +kernel)) (Block.ok.part holds33_53 0 2302 (by decide +kernel)))

theorem holds32_45 : Block.ok 12 data32_45 :=
  Block.pass (b := (Block.add (Block.part data33_51 925 3162) (Block.part data33_52 0 1517))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_51 925 3162 (by decide +kernel)) (Block.ok.part holds33_52 0 1517 (by decide +kernel)))

theorem holds32_44 : Block.ok 12 data32_44 :=
  Block.pass (b := (Block.add (Block.part data33_50 590 3497) (Block.part data33_51 0 925))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_50 590 3497 (by decide +kernel)) (Block.ok.part holds33_51 0 925 (by decide +kernel)))

theorem holds32_43 : Block.ok 12 data32_43 :=
  Block.pass (b := (Block.add (Block.part data33_49 337 3750) (Block.part data33_50 0 590))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_49 337 3750 (by decide +kernel)) (Block.ok.part holds33_50 0 590 (by decide +kernel)))

theorem holds32_42 : Block.ok 12 data32_42 :=
  Block.pass (b := (Block.add (Block.part data33_47 4051 36) (Block.add data33_48 (Block.part data33_49 0 337)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_47 4051 36 (by decide +kernel)) (Block.ok.add holds33_48 (Block.ok.part holds33_49 0 337 (by decide +kernel))))

theorem holds32_41 : Block.ok 12 data32_41 :=
  Block.pass (b := (Block.add (Block.part data33_46 3628 459) (Block.part data33_47 0 4051))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_46 3628 459 (by decide +kernel)) (Block.ok.part holds33_47 0 4051 (by decide +kernel)))

theorem holds32_40 : Block.ok 12 data32_40 :=
  Block.pass (b := (Block.add (Block.part data33_45 3213 874) (Block.part data33_46 0 3628))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_45 3213 874 (by decide +kernel)) (Block.ok.part holds33_46 0 3628 (by decide +kernel)))

theorem holds32_39 : Block.ok 12 data32_39 :=
  Block.pass (b := (Block.add (Block.part data33_44 2727 1360) (Block.part data33_45 0 3213))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_44 2727 1360 (by decide +kernel)) (Block.ok.part holds33_45 0 3213 (by decide +kernel)))

theorem holds32_38 : Block.ok 12 data32_38 :=
  Block.pass (b := (Block.add (Block.part data33_43 2089 1998) (Block.part data33_44 0 2727))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_43 2089 1998 (by decide +kernel)) (Block.ok.part holds33_44 0 2727 (by decide +kernel)))

theorem holds32_37 : Block.ok 12 data32_37 :=
  Block.pass (b := (Block.add (Block.part data33_42 1367 2720) (Block.part data33_43 0 2089))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_42 1367 2720 (by decide +kernel)) (Block.ok.part holds33_43 0 2089 (by decide +kernel)))

theorem holds32_36 : Block.ok 12 data32_36 :=
  Block.pass (b := (Block.add (Block.part data33_41 715 3372) (Block.part data33_42 0 1367))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_41 715 3372 (by decide +kernel)) (Block.ok.part holds33_42 0 1367 (by decide +kernel)))

theorem holds32_35 : Block.ok 12 data32_35 :=
  Block.pass (b := (Block.add (Block.part data33_40 136 3951) (Block.part data33_41 0 715))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_40 136 3951 (by decide +kernel)) (Block.ok.part holds33_41 0 715 (by decide +kernel)))

theorem holds32_34 : Block.ok 12 data32_34 :=
  Block.pass (b := (Block.add (Block.part data33_38 3707 380) (Block.add data33_39 (Block.part data33_40 0 136)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_38 3707 380 (by decide +kernel)) (Block.ok.add holds33_39 (Block.ok.part holds33_40 0 136 (by decide +kernel))))

theorem holds32_33 : Block.ok 12 data32_33 :=
  Block.pass (b := (Block.add (Block.part data33_37 3199 888) (Block.part data33_38 0 3707))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_37 3199 888 (by decide +kernel)) (Block.ok.part holds33_38 0 3707 (by decide +kernel)))

theorem holds32_32 : Block.ok 12 data32_32 :=
  Block.pass (b := (Block.add (Block.part data33_36 2550 1537) (Block.part data33_37 0 3199))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_36 2550 1537 (by decide +kernel)) (Block.ok.part holds33_37 0 3199 (by decide +kernel)))

theorem holds32_31 : Block.ok 12 data32_31 :=
  Block.pass (b := (Block.add (Block.part data33_35 2008 2079) (Block.part data33_36 0 2550))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_35 2008 2079 (by decide +kernel)) (Block.ok.part holds33_36 0 2550 (by decide +kernel)))

theorem holds32_30 : Block.ok 12 data32_30 :=
  Block.pass (b := (Block.add (Block.part data33_34 1459 2628) (Block.part data33_35 0 2008))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_34 1459 2628 (by decide +kernel)) (Block.ok.part holds33_35 0 2008 (by decide +kernel)))

theorem holds32_29 : Block.ok 12 data32_29 :=
  Block.pass (b := (Block.add (Block.part data33_33 1083 3004) (Block.part data33_34 0 1459))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_33 1083 3004 (by decide +kernel)) (Block.ok.part holds33_34 0 1459 (by decide +kernel)))
