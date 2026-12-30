module

public import PeakReview.Proofs.Press12.Part00204

/-! Terminal root 12. The kernel checks every transition on 145,642 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds30_54 : Block.ok 12 data30_54 :=
  Block.pass (b := (Block.add (Block.part data31_64 2935 1125) (Block.part data31_65 0 3768))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_64 2935 1125 (by decide +kernel)) (Block.ok.part holds31_65 0 3768 (by decide +kernel)))

theorem holds30_53 : Block.ok 12 data30_53 :=
  Block.pass (b := (Block.add (Block.part data31_63 2048 2011) (Block.part data31_64 0 2935))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_63 2048 2011 (by decide +kernel)) (Block.ok.part holds31_64 0 2935 (by decide +kernel)))

theorem holds30_52 : Block.ok 12 data30_52 :=
  Block.pass (b := (Block.add (Block.part data31_62 1201 2859) (Block.part data31_63 0 2048))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_62 1201 2859 (by decide +kernel)) (Block.ok.part holds31_63 0 2048 (by decide +kernel)))

theorem holds30_51 : Block.ok 12 data30_51 :=
  Block.pass (b := (Block.add (Block.part data31_61 255 3805) (Block.part data31_62 0 1201))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_61 255 3805 (by decide +kernel)) (Block.ok.part holds31_62 0 1201 (by decide +kernel)))

theorem holds30_50 : Block.ok 12 data30_50 :=
  Block.pass (b := (Block.add (Block.part data31_59 3488 572) (Block.add data31_60 (Block.part data31_61 0 255)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_59 3488 572 (by decide +kernel)) (Block.ok.add holds31_60 (Block.ok.part holds31_61 0 255 (by decide +kernel))))

theorem holds30_49 : Block.ok 12 data30_49 :=
  Block.pass (b := (Block.add (Block.part data31_58 2667 1393) (Block.part data31_59 0 3488))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_58 2667 1393 (by decide +kernel)) (Block.ok.part holds31_59 0 3488 (by decide +kernel)))

theorem holds30_48 : Block.ok 12 data30_48 :=
  Block.pass (b := (Block.add (Block.part data31_57 1757 2303) (Block.part data31_58 0 2667))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_57 1757 2303 (by decide +kernel)) (Block.ok.part holds31_58 0 2667 (by decide +kernel)))

theorem holds30_47 : Block.ok 12 data30_47 :=
  Block.pass (b := (Block.add (Block.part data31_56 869 3191) (Block.part data31_57 0 1757))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_56 869 3191 (by decide +kernel)) (Block.ok.part holds31_57 0 1757 (by decide +kernel)))

theorem holds30_46 : Block.ok 12 data30_46 :=
  Block.pass (b := (Block.add (Block.part data31_54 4037 22) (Block.add data31_55 (Block.part data31_56 0 869)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_54 4037 22 (by decide +kernel)) (Block.ok.add holds31_55 (Block.ok.part holds31_56 0 869 (by decide +kernel))))

theorem holds30_45 : Block.ok 12 data30_45 :=
  Block.pass (b := (Block.add (Block.part data31_53 3174 886) (Block.part data31_54 0 4037))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_53 3174 886 (by decide +kernel)) (Block.ok.part holds31_54 0 4037 (by decide +kernel)))

theorem holds30_44 : Block.ok 12 data30_44 :=
  Block.pass (b := (Block.add (Block.part data31_52 2362 1698) (Block.part data31_53 0 3174))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_52 2362 1698 (by decide +kernel)) (Block.ok.part holds31_53 0 3174 (by decide +kernel)))

theorem holds30_43 : Block.ok 12 data30_43 :=
  Block.pass (b := (Block.add (Block.part data31_51 1489 2571) (Block.part data31_52 0 2362))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_51 1489 2571 (by decide +kernel)) (Block.ok.part holds31_52 0 2362 (by decide +kernel)))

theorem holds30_42 : Block.ok 12 data30_42 :=
  Block.pass (b := (Block.add (Block.part data31_50 601 3459) (Block.part data31_51 0 1489))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_50 601 3459 (by decide +kernel)) (Block.ok.part holds31_51 0 1489 (by decide +kernel)))

theorem holds30_41 : Block.ok 12 data30_41 :=
  Block.pass (b := (Block.add (Block.part data31_48 3764 296) (Block.add data31_49 (Block.part data31_50 0 601)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_48 3764 296 (by decide +kernel)) (Block.ok.add holds31_49 (Block.ok.part holds31_50 0 601 (by decide +kernel))))

theorem holds30_40 : Block.ok 12 data30_40 :=
  Block.pass (b := (Block.add (Block.part data31_47 2885 1175) (Block.part data31_48 0 3764))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_47 2885 1175 (by decide +kernel)) (Block.ok.part holds31_48 0 3764 (by decide +kernel)))

theorem holds30_39 : Block.ok 12 data30_39 :=
  Block.pass (b := (Block.add (Block.part data31_46 1874 2186) (Block.part data31_47 0 2885))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_46 1874 2186 (by decide +kernel)) (Block.ok.part holds31_47 0 2885 (by decide +kernel)))

theorem holds30_38 : Block.ok 12 data30_38 :=
  Block.pass (b := (Block.add (Block.part data31_45 1106 2953) (Block.part data31_46 0 1874))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_45 1106 2953 (by decide +kernel)) (Block.ok.part holds31_46 0 1874 (by decide +kernel)))

theorem holds30_37 : Block.ok 12 data30_37 :=
  Block.pass (b := (Block.add (Block.part data31_44 184 3876) (Block.part data31_45 0 1106))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_44 184 3876 (by decide +kernel)) (Block.ok.part holds31_45 0 1106 (by decide +kernel)))

theorem holds30_36 : Block.ok 12 data30_36 :=
  Block.pass (b := (Block.add (Block.part data31_42 3469 591) (Block.add data31_43 (Block.part data31_44 0 184)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_42 3469 591 (by decide +kernel)) (Block.ok.add holds31_43 (Block.ok.part holds31_44 0 184 (by decide +kernel))))

theorem holds30_35 : Block.ok 12 data30_35 :=
  Block.pass (b := (Block.add (Block.part data31_41 2905 1155) (Block.part data31_42 0 3469))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_41 2905 1155 (by decide +kernel)) (Block.ok.part holds31_42 0 3469 (by decide +kernel)))

theorem holds30_34 : Block.ok 12 data30_34 :=
  Block.pass (b := (Block.add (Block.part data31_40 2323 1737) (Block.part data31_41 0 2905))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_40 2323 1737 (by decide +kernel)) (Block.ok.part holds31_41 0 2905 (by decide +kernel)))

theorem holds30_33 : Block.ok 12 data30_33 :=
  Block.pass (b := (Block.add (Block.part data31_39 1649 2411) (Block.part data31_40 0 2323))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_39 1649 2411 (by decide +kernel)) (Block.ok.part holds31_40 0 2323 (by decide +kernel)))

theorem holds30_32 : Block.ok 12 data30_32 :=
  Block.pass (b := (Block.add (Block.part data31_38 769 3291) (Block.part data31_39 0 1649))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_38 769 3291 (by decide +kernel)) (Block.ok.part holds31_39 0 1649 (by decide +kernel)))

theorem holds30_31 : Block.ok 12 data30_31 :=
  Block.pass (b := (Block.add (Block.part data31_36 3914 145) (Block.add data31_37 (Block.part data31_38 0 769)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_36 3914 145 (by decide +kernel)) (Block.ok.add holds31_37 (Block.ok.part holds31_38 0 769 (by decide +kernel))))

theorem holds30_30 : Block.ok 12 data30_30 :=
  Block.pass (b := (Block.add (Block.part data31_35 3131 929) (Block.part data31_36 0 3914))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_35 3131 929 (by decide +kernel)) (Block.ok.part holds31_36 0 3914 (by decide +kernel)))

theorem holds30_29 : Block.ok 12 data30_29 :=
  Block.pass (b := (Block.add (Block.part data31_34 2311 1749) (Block.part data31_35 0 3131))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_34 2311 1749 (by decide +kernel)) (Block.ok.part holds31_35 0 3131 (by decide +kernel)))

theorem holds30_28 : Block.ok 12 data30_28 :=
  Block.pass (b := (Block.add (Block.part data31_33 1523 2537) (Block.part data31_34 0 2311))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_33 1523 2537 (by decide +kernel)) (Block.ok.part holds31_34 0 2311 (by decide +kernel)))

theorem holds30_27 : Block.ok 12 data30_27 :=
  Block.pass (b := (Block.add (Block.part data31_32 708 3352) (Block.part data31_33 0 1523))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_32 708 3352 (by decide +kernel)) (Block.ok.part holds31_33 0 1523 (by decide +kernel)))

theorem holds30_26 : Block.ok 12 data30_26 :=
  Block.pass (b := (Block.add (Block.part data31_30 4026 34) (Block.add data31_31 (Block.part data31_32 0 708)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_30 4026 34 (by decide +kernel)) (Block.ok.add holds31_31 (Block.ok.part holds31_32 0 708 (by decide +kernel))))

theorem holds30_25 : Block.ok 12 data30_25 :=
  Block.pass (b := (Block.add (Block.part data31_29 3303 757) (Block.part data31_30 0 4026))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_29 3303 757 (by decide +kernel)) (Block.ok.part holds31_30 0 4026 (by decide +kernel)))

theorem holds30_24 : Block.ok 12 data30_24 :=
  Block.pass (b := (Block.add (Block.part data31_28 2579 1481) (Block.part data31_29 0 3303))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_28 2579 1481 (by decide +kernel)) (Block.ok.part holds31_29 0 3303 (by decide +kernel)))

theorem holds30_23 : Block.ok 12 data30_23 :=
  Block.pass (b := (Block.add (Block.part data31_27 1940 2119) (Block.part data31_28 0 2579))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_27 1940 2119 (by decide +kernel)) (Block.ok.part holds31_28 0 2579 (by decide +kernel)))

theorem holds30_22 : Block.ok 12 data30_22 :=
  Block.pass (b := (Block.add (Block.part data31_26 985 3075) (Block.part data31_27 0 1940))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_26 985 3075 (by decide +kernel)) (Block.ok.part holds31_27 0 1940 (by decide +kernel)))

theorem holds30_21 : Block.ok 12 data30_21 :=
  Block.pass (b := (Block.add (Block.part data31_25 28 4032) (Block.part data31_26 0 985))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_25 28 4032 (by decide +kernel)) (Block.ok.part holds31_26 0 985 (by decide +kernel)))

theorem holds30_20 : Block.ok 12 data30_20 :=
  Block.pass (b := (Block.add (Block.part data31_23 3312 748) (Block.add data31_24 (Block.part data31_25 0 28)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_23 3312 748 (by decide +kernel)) (Block.ok.add holds31_24 (Block.ok.part holds31_25 0 28 (by decide +kernel))))

theorem holds30_19 : Block.ok 12 data30_19 :=
  Block.pass (b := (Block.add (Block.part data31_22 2647 1413) (Block.part data31_23 0 3312))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_22 2647 1413 (by decide +kernel)) (Block.ok.part holds31_23 0 3312 (by decide +kernel)))
