module

public import PeakReview.Proofs.Edge16S104.Part00055

/-! Terminal root 16. The kernel checks every transition on 166,753 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2126 1894) (Block.part data18_3 0 2964))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2126 1894 (by decide +kernel)) (Block.ok.part holds18_3 0 2964 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1216 2804) (Block.part data18_2 0 2126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1216 2804 (by decide +kernel)) (Block.ok.part holds18_2 0 2126 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1216 (by decide +kernel)))

theorem holds16_55 : Block.ok 16 data16_55 :=
  Block.pass (b := (Block.add (Block.part data17_79 2094 1923) data17_80)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_79 2094 1923 (by decide +kernel)) holds17_80)

theorem holds16_54 : Block.ok 16 data16_54 :=
  Block.pass (b := (Block.add (Block.part data17_77 3957 60) (Block.add data17_78 (Block.part data17_79 0 2094)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_77 3957 60 (by decide +kernel)) (Block.ok.add holds17_78 (Block.ok.part holds17_79 0 2094 (by decide +kernel))))

theorem holds16_53 : Block.ok 16 data16_53 :=
  Block.pass (b := (Block.add (Block.part data17_76 1829 2189) (Block.part data17_77 0 3957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_76 1829 2189 (by decide +kernel)) (Block.ok.part holds17_77 0 3957 (by decide +kernel)))

theorem holds16_52 : Block.ok 16 data16_52 :=
  Block.pass (b := (Block.add (Block.part data17_74 3693 325) (Block.add data17_75 (Block.part data17_76 0 1829)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_74 3693 325 (by decide +kernel)) (Block.ok.add holds17_75 (Block.ok.part holds17_76 0 1829 (by decide +kernel))))

theorem holds16_51 : Block.ok 16 data16_51 :=
  Block.pass (b := (Block.add (Block.part data17_73 1516 2501) (Block.part data17_74 0 3693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_73 1516 2501 (by decide +kernel)) (Block.ok.part holds17_74 0 3693 (by decide +kernel)))

theorem holds16_50 : Block.ok 16 data16_50 :=
  Block.pass (b := (Block.add (Block.part data17_71 3578 440) (Block.add data17_72 (Block.part data17_73 0 1516)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_71 3578 440 (by decide +kernel)) (Block.ok.add holds17_72 (Block.ok.part holds17_73 0 1516 (by decide +kernel))))

theorem holds16_49 : Block.ok 16 data16_49 :=
  Block.pass (b := (Block.add (Block.part data17_70 1409 2608) (Block.part data17_71 0 3578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_70 1409 2608 (by decide +kernel)) (Block.ok.part holds17_71 0 3578 (by decide +kernel)))

theorem holds16_48 : Block.ok 16 data16_48 :=
  Block.pass (b := (Block.add (Block.part data17_68 3271 746) (Block.add data17_69 (Block.part data17_70 0 1409)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_68 3271 746 (by decide +kernel)) (Block.ok.add holds17_69 (Block.ok.part holds17_70 0 1409 (by decide +kernel))))

theorem holds16_47 : Block.ok 16 data16_47 :=
  Block.pass (b := (Block.add (Block.part data17_67 1167 2851) (Block.part data17_68 0 3271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_67 1167 2851 (by decide +kernel)) (Block.ok.part holds17_68 0 3271 (by decide +kernel)))

theorem holds16_46 : Block.ok 16 data16_46 :=
  Block.pass (b := (Block.add (Block.part data17_65 3064 954) (Block.add data17_66 (Block.part data17_67 0 1167)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_65 3064 954 (by decide +kernel)) (Block.ok.add holds17_66 (Block.ok.part holds17_67 0 1167 (by decide +kernel))))

theorem holds16_45 : Block.ok 16 data16_45 :=
  Block.pass (b := (Block.add (Block.part data17_64 938 3079) (Block.part data17_65 0 3064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_64 938 3079 (by decide +kernel)) (Block.ok.part holds17_65 0 3064 (by decide +kernel)))

theorem holds16_44 : Block.ok 16 data16_44 :=
  Block.pass (b := (Block.add (Block.part data17_62 2778 1240) (Block.add data17_63 (Block.part data17_64 0 938)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_62 2778 1240 (by decide +kernel)) (Block.ok.add holds17_63 (Block.ok.part holds17_64 0 938 (by decide +kernel))))

theorem holds16_43 : Block.ok 16 data16_43 :=
  Block.pass (b := (Block.add (Block.part data17_61 642 3375) (Block.part data17_62 0 2778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_61 642 3375 (by decide +kernel)) (Block.ok.part holds17_62 0 2778 (by decide +kernel)))

theorem holds16_42 : Block.ok 16 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_59 2607 1410) (Block.add data17_60 (Block.part data17_61 0 642)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_59 2607 1410 (by decide +kernel)) (Block.ok.add holds17_60 (Block.ok.part holds17_61 0 642 (by decide +kernel))))

theorem holds16_41 : Block.ok 16 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_58 549 3469) (Block.part data17_59 0 2607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_58 549 3469 (by decide +kernel)) (Block.ok.part holds17_59 0 2607 (by decide +kernel)))

theorem holds16_40 : Block.ok 16 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_56 2426 1592) (Block.add data17_57 (Block.part data17_58 0 549)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_56 2426 1592 (by decide +kernel)) (Block.ok.add holds17_57 (Block.ok.part holds17_58 0 549 (by decide +kernel))))

theorem holds16_39 : Block.ok 16 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_55 360 3657) (Block.part data17_56 0 2426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_55 360 3657 (by decide +kernel)) (Block.ok.part holds17_56 0 2426 (by decide +kernel)))

theorem holds16_38 : Block.ok 16 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_53 2196 1822) (Block.add data17_54 (Block.part data17_55 0 360)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 2196 1822 (by decide +kernel)) (Block.ok.add holds17_54 (Block.ok.part holds17_55 0 360 (by decide +kernel))))

theorem holds16_37 : Block.ok 16 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_52 134 3883) (Block.part data17_53 0 2196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_52 134 3883 (by decide +kernel)) (Block.ok.part holds17_53 0 2196 (by decide +kernel)))

theorem holds16_36 : Block.ok 16 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_50 2175 1842) (Block.add data17_51 (Block.part data17_52 0 134)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 2175 1842 (by decide +kernel)) (Block.ok.add holds17_51 (Block.ok.part holds17_52 0 134 (by decide +kernel))))

theorem holds16_35 : Block.ok 16 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_49 82 3936) (Block.part data17_50 0 2175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_49 82 3936 (by decide +kernel)) (Block.ok.part holds17_50 0 2175 (by decide +kernel)))

theorem holds16_34 : Block.ok 16 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_47 2177 1841) (Block.add data17_48 (Block.part data17_49 0 82)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_47 2177 1841 (by decide +kernel)) (Block.ok.add holds17_48 (Block.ok.part holds17_49 0 82 (by decide +kernel))))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_46 139 3878) (Block.part data17_47 0 2177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 139 3878 (by decide +kernel)) (Block.ok.part holds17_47 0 2177 (by decide +kernel)))

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_44 2212 1806) (Block.add data17_45 (Block.part data17_46 0 139)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 2212 1806 (by decide +kernel)) (Block.ok.add holds17_45 (Block.ok.part holds17_46 0 139 (by decide +kernel))))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_43 362 3655) (Block.part data17_44 0 2212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 362 3655 (by decide +kernel)) (Block.ok.part holds17_44 0 2212 (by decide +kernel)))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_41 2415 1602) (Block.add data17_42 (Block.part data17_43 0 362)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 2415 1602 (by decide +kernel)) (Block.ok.add holds17_42 (Block.ok.part holds17_43 0 362 (by decide +kernel))))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_40 636 3382) (Block.part data17_41 0 2415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 636 3382 (by decide +kernel)) (Block.ok.part holds17_41 0 2415 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_38 2701 1317) (Block.add data17_39 (Block.part data17_40 0 636)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 2701 1317 (by decide +kernel)) (Block.ok.add holds17_39 (Block.ok.part holds17_40 0 636 (by decide +kernel))))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_37 896 3121) (Block.part data17_38 0 2701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 896 3121 (by decide +kernel)) (Block.ok.part holds17_38 0 2701 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_35 3247 771) (Block.add data17_36 (Block.part data17_37 0 896)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 3247 771 (by decide +kernel)) (Block.ok.add holds17_36 (Block.ok.part holds17_37 0 896 (by decide +kernel))))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_34 1555 2462) (Block.part data17_35 0 3247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 1555 2462 (by decide +kernel)) (Block.ok.part holds17_35 0 3247 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_32 3727 290) (Block.add data17_33 (Block.part data17_34 0 1555)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 3727 290 (by decide +kernel)) (Block.ok.add holds17_33 (Block.ok.part holds17_34 0 1555 (by decide +kernel))))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_31 1948 2070) (Block.part data17_32 0 3727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 1948 2070 (by decide +kernel)) (Block.ok.part holds17_32 0 3727 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_30 363 3654) (Block.part data17_31 0 1948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 363 3654 (by decide +kernel)) (Block.ok.part holds17_31 0 1948 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_28 2664 1353) (Block.add data17_29 (Block.part data17_30 0 363)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2664 1353 (by decide +kernel)) (Block.ok.add holds17_29 (Block.ok.part holds17_30 0 363 (by decide +kernel))))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_27 1006 3011) (Block.part data17_28 0 2664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1006 3011 (by decide +kernel)) (Block.ok.part holds17_28 0 2664 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_25 3278 739) (Block.add data17_26 (Block.part data17_27 0 1006)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 3278 739 (by decide +kernel)) (Block.ok.add holds17_26 (Block.ok.part holds17_27 0 1006 (by decide +kernel))))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_24 1720 2298) (Block.part data17_25 0 3278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 1720 2298 (by decide +kernel)) (Block.ok.part holds17_25 0 3278 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_23 120 3897) (Block.part data17_24 0 1720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 120 3897 (by decide +kernel)) (Block.ok.part holds17_24 0 1720 (by decide +kernel)))
