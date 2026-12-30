module

public import PeakReview.Proofs.Press22.Part00104

/-! Terminal root 22. The kernel checks every transition on 146,260 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds28_10 : Block.ok 22 data28_10 :=
  Block.pass (b := (Block.add (Block.part data29_10 719 3333) (Block.part data29_11 0 977))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_10 719 3333 (by decide +kernel)) (Block.ok.part holds29_11 0 977 (by decide +kernel)))

theorem holds28_9 : Block.ok 22 data28_9 :=
  Block.pass (b := (Block.add (Block.part data29_9 464 3589) (Block.part data29_10 0 719))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_9 464 3589 (by decide +kernel)) (Block.ok.part holds29_10 0 719 (by decide +kernel)))

theorem holds28_8 : Block.ok 22 data28_8 :=
  Block.pass (b := (Block.add (Block.part data29_8 224 3828) (Block.part data29_9 0 464))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_8 224 3828 (by decide +kernel)) (Block.ok.part holds29_9 0 464 (by decide +kernel)))

theorem holds28_7 : Block.ok 22 data28_7 :=
  Block.pass (b := (Block.add (Block.part data29_7 119 3934) (Block.part data29_8 0 224))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_7 119 3934 (by decide +kernel)) (Block.ok.part holds29_8 0 224 (by decide +kernel)))

theorem holds28_6 : Block.ok 22 data28_6 :=
  Block.pass (b := (Block.add (Block.part data29_6 8 4044) (Block.part data29_7 0 119))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_6 8 4044 (by decide +kernel)) (Block.ok.part holds29_7 0 119 (by decide +kernel)))

theorem holds28_5 : Block.ok 22 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_4 3878 174) (Block.add data29_5 (Block.part data29_6 0 8)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_4 3878 174 (by decide +kernel)) (Block.ok.add holds29_5 (Block.ok.part holds29_6 0 8 (by decide +kernel))))

theorem holds28_4 : Block.ok 22 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_3 3721 332) (Block.part data29_4 0 3878))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 3721 332 (by decide +kernel)) (Block.ok.part holds29_4 0 3878 (by decide +kernel)))

theorem holds28_3 : Block.ok 22 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_2 3729 323) (Block.part data29_3 0 3721))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 3729 323 (by decide +kernel)) (Block.ok.part holds29_3 0 3721 (by decide +kernel)))

theorem holds28_2 : Block.ok 22 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_1 3762 291) (Block.part data29_2 0 3729))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 3762 291 (by decide +kernel)) (Block.ok.part holds29_2 0 3729 (by decide +kernel)))

theorem holds28_1 : Block.ok 22 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 3816 236) (Block.part data29_1 0 3762))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 3816 236 (by decide +kernel)) (Block.ok.part holds29_1 0 3762 (by decide +kernel)))

theorem holds28_0 : Block.ok 22 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 3816)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 3816 (by decide +kernel))

theorem holds27_57 : Block.ok 22 data27_57 :=
  Block.pass (b := (Block.part data28_66 122 3943)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_66 122 3943 (by decide +kernel))

theorem holds27_56 : Block.ok 22 data27_56 :=
  Block.pass (b := (Block.add (Block.part data28_64 3918 146) (Block.add data28_65 (Block.part data28_66 0 122)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_64 3918 146 (by decide +kernel)) (Block.ok.add holds28_65 (Block.ok.part holds28_66 0 122 (by decide +kernel))))

theorem holds27_55 : Block.ok 22 data27_55 :=
  Block.pass (b := (Block.add (Block.part data28_63 3539 525) (Block.part data28_64 0 3918))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_63 3539 525 (by decide +kernel)) (Block.ok.part holds28_64 0 3918 (by decide +kernel)))

theorem holds27_54 : Block.ok 22 data27_54 :=
  Block.pass (b := (Block.add (Block.part data28_62 2898 1166) (Block.part data28_63 0 3539))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_62 2898 1166 (by decide +kernel)) (Block.ok.part holds28_63 0 3539 (by decide +kernel)))

theorem holds27_53 : Block.ok 22 data27_53 :=
  Block.pass (b := (Block.add (Block.part data28_61 2260 1804) (Block.part data28_62 0 2898))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_61 2260 1804 (by decide +kernel)) (Block.ok.part holds28_62 0 2898 (by decide +kernel)))

theorem holds27_52 : Block.ok 22 data27_52 :=
  Block.pass (b := (Block.add (Block.part data28_60 1473 2591) (Block.part data28_61 0 2260))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_60 1473 2591 (by decide +kernel)) (Block.ok.part holds28_61 0 2260 (by decide +kernel)))

theorem holds27_51 : Block.ok 22 data27_51 :=
  Block.pass (b := (Block.add (Block.part data28_59 665 3399) (Block.part data28_60 0 1473))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_59 665 3399 (by decide +kernel)) (Block.ok.part holds28_60 0 1473 (by decide +kernel)))

theorem holds27_50 : Block.ok 22 data27_50 :=
  Block.pass (b := (Block.add (Block.part data28_57 3855 209) (Block.add data28_58 (Block.part data28_59 0 665)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_57 3855 209 (by decide +kernel)) (Block.ok.add holds28_58 (Block.ok.part holds28_59 0 665 (by decide +kernel))))

theorem holds27_49 : Block.ok 22 data27_49 :=
  Block.pass (b := (Block.add (Block.part data28_56 2922 1142) (Block.part data28_57 0 3855))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_56 2922 1142 (by decide +kernel)) (Block.ok.part holds28_57 0 3855 (by decide +kernel)))

theorem holds27_48 : Block.ok 22 data27_48 :=
  Block.pass (b := (Block.add (Block.part data28_55 2226 1838) (Block.part data28_56 0 2922))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_55 2226 1838 (by decide +kernel)) (Block.ok.part holds28_56 0 2922 (by decide +kernel)))

theorem holds27_47 : Block.ok 22 data27_47 :=
  Block.pass (b := (Block.add (Block.part data28_54 1549 2515) (Block.part data28_55 0 2226))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_54 1549 2515 (by decide +kernel)) (Block.ok.part holds28_55 0 2226 (by decide +kernel)))

theorem holds27_46 : Block.ok 22 data27_46 :=
  Block.pass (b := (Block.add (Block.part data28_53 831 3233) (Block.part data28_54 0 1549))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_53 831 3233 (by decide +kernel)) (Block.ok.part holds28_54 0 1549 (by decide +kernel)))

theorem holds27_45 : Block.ok 22 data27_45 :=
  Block.pass (b := (Block.add (Block.part data28_52 211 3853) (Block.part data28_53 0 831))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_52 211 3853 (by decide +kernel)) (Block.ok.part holds28_53 0 831 (by decide +kernel)))

theorem holds27_44 : Block.ok 22 data27_44 :=
  Block.pass (b := (Block.add (Block.part data28_50 3558 506) (Block.add data28_51 (Block.part data28_52 0 211)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_50 3558 506 (by decide +kernel)) (Block.ok.add holds28_51 (Block.ok.part holds28_52 0 211 (by decide +kernel))))

theorem holds27_43 : Block.ok 22 data27_43 :=
  Block.pass (b := (Block.add (Block.part data28_49 2817 1247) (Block.part data28_50 0 3558))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_49 2817 1247 (by decide +kernel)) (Block.ok.part holds28_50 0 3558 (by decide +kernel)))

theorem holds27_42 : Block.ok 22 data27_42 :=
  Block.pass (b := (Block.add (Block.part data28_48 2079 1985) (Block.part data28_49 0 2817))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_48 2079 1985 (by decide +kernel)) (Block.ok.part holds28_49 0 2817 (by decide +kernel)))

theorem holds27_41 : Block.ok 22 data27_41 :=
  Block.pass (b := (Block.add (Block.part data28_47 1362 2702) (Block.part data28_48 0 2079))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_47 1362 2702 (by decide +kernel)) (Block.ok.part holds28_48 0 2079 (by decide +kernel)))

theorem holds27_40 : Block.ok 22 data27_40 :=
  Block.pass (b := (Block.add (Block.part data28_46 654 3410) (Block.part data28_47 0 1362))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_46 654 3410 (by decide +kernel)) (Block.ok.part holds28_47 0 1362 (by decide +kernel)))

theorem holds27_39 : Block.ok 22 data27_39 :=
  Block.pass (b := (Block.add (Block.part data28_45 35 4029) (Block.part data28_46 0 654))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_45 35 4029 (by decide +kernel)) (Block.ok.part holds28_46 0 654 (by decide +kernel)))

theorem holds27_38 : Block.ok 22 data27_38 :=
  Block.pass (b := (Block.add (Block.part data28_43 3545 519) (Block.add data28_44 (Block.part data28_45 0 35)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_43 3545 519 (by decide +kernel)) (Block.ok.add holds28_44 (Block.ok.part holds28_45 0 35 (by decide +kernel))))

theorem holds27_37 : Block.ok 22 data27_37 :=
  Block.pass (b := (Block.add (Block.part data28_42 3180 884) (Block.part data28_43 0 3545))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_42 3180 884 (by decide +kernel)) (Block.ok.part holds28_43 0 3545 (by decide +kernel)))

theorem holds27_36 : Block.ok 22 data27_36 :=
  Block.pass (b := (Block.add (Block.part data28_41 2793 1271) (Block.part data28_42 0 3180))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_41 2793 1271 (by decide +kernel)) (Block.ok.part holds28_42 0 3180 (by decide +kernel)))

theorem holds27_35 : Block.ok 22 data27_35 :=
  Block.pass (b := (Block.add (Block.part data28_40 2392 1672) (Block.part data28_41 0 2793))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_40 2392 1672 (by decide +kernel)) (Block.ok.part holds28_41 0 2793 (by decide +kernel)))

theorem holds27_34 : Block.ok 22 data27_34 :=
  Block.pass (b := (Block.add (Block.part data28_39 1937 2127) (Block.part data28_40 0 2392))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_39 1937 2127 (by decide +kernel)) (Block.ok.part holds28_40 0 2392 (by decide +kernel)))

theorem holds27_33 : Block.ok 22 data27_33 :=
  Block.pass (b := (Block.add (Block.part data28_38 1527 2537) (Block.part data28_39 0 1937))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_38 1527 2537 (by decide +kernel)) (Block.ok.part holds28_39 0 1937 (by decide +kernel)))
