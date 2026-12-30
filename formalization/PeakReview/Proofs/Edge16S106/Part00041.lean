module

public import PeakReview.Proofs.Edge16S106.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,380 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 2379 1640) (Block.part data24_4 0 1919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 2379 1640 (by decide +kernel)) (Block.ok.part holds24_4 0 1919 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 2802 1217) (Block.part data24_3 0 2379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 2802 1217 (by decide +kernel)) (Block.ok.part holds24_3 0 2379 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3220 799) (Block.part data24_2 0 2802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3220 799 (by decide +kernel)) (Block.ok.part holds24_2 0 2802 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3606 412) (Block.part data24_1 0 3220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3606 412 (by decide +kernel)) (Block.ok.part holds24_1 0 3220 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3606)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3606 (by decide +kernel))

theorem holds22_60 : Block.ok 16 data22_60 :=
  Block.pass (b := (Block.part data23_63 103 3881)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_63 103 3881 (by decide +kernel))

theorem holds22_59 : Block.ok 16 data22_59 :=
  Block.pass (b := (Block.add (Block.part data23_61 3968 15) (Block.add data23_62 (Block.part data23_63 0 103)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_61 3968 15 (by decide +kernel)) (Block.ok.add holds23_62 (Block.ok.part holds23_63 0 103 (by decide +kernel))))

theorem holds22_58 : Block.ok 16 data22_58 :=
  Block.pass (b := (Block.add (Block.part data23_60 3857 127) (Block.part data23_61 0 3968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_60 3857 127 (by decide +kernel)) (Block.ok.part holds23_61 0 3968 (by decide +kernel)))

theorem holds22_57 : Block.ok 16 data22_57 :=
  Block.pass (b := (Block.add (Block.part data23_59 3688 296) (Block.part data23_60 0 3857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_59 3688 296 (by decide +kernel)) (Block.ok.part holds23_60 0 3857 (by decide +kernel)))

theorem holds22_56 : Block.ok 16 data22_56 :=
  Block.pass (b := (Block.add (Block.part data23_58 3547 436) (Block.part data23_59 0 3688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_58 3547 436 (by decide +kernel)) (Block.ok.part holds23_59 0 3688 (by decide +kernel)))

theorem holds22_55 : Block.ok 16 data22_55 :=
  Block.pass (b := (Block.add (Block.part data23_57 3277 707) (Block.part data23_58 0 3547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_57 3277 707 (by decide +kernel)) (Block.ok.part holds23_58 0 3547 (by decide +kernel)))

theorem holds22_54 : Block.ok 16 data22_54 :=
  Block.pass (b := (Block.add (Block.part data23_56 2947 1036) (Block.part data23_57 0 3277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_56 2947 1036 (by decide +kernel)) (Block.ok.part holds23_57 0 3277 (by decide +kernel)))

theorem holds22_53 : Block.ok 16 data22_53 :=
  Block.pass (b := (Block.add (Block.part data23_55 2713 1271) (Block.part data23_56 0 2947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_55 2713 1271 (by decide +kernel)) (Block.ok.part holds23_56 0 2947 (by decide +kernel)))

theorem holds22_52 : Block.ok 16 data22_52 :=
  Block.pass (b := (Block.add (Block.part data23_54 2437 1547) (Block.part data23_55 0 2713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_54 2437 1547 (by decide +kernel)) (Block.ok.part holds23_55 0 2713 (by decide +kernel)))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part data23_53 2181 1802) (Block.part data23_54 0 2437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_53 2181 1802 (by decide +kernel)) (Block.ok.part holds23_54 0 2437 (by decide +kernel)))

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part data23_52 1796 2188) (Block.part data23_53 0 2181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_52 1796 2188 (by decide +kernel)) (Block.ok.part holds23_53 0 2181 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.add (Block.part data23_51 1330 2654) (Block.part data23_52 0 1796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_51 1330 2654 (by decide +kernel)) (Block.ok.part holds23_52 0 1796 (by decide +kernel)))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part data23_50 740 3243) (Block.part data23_51 0 1330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_50 740 3243 (by decide +kernel)) (Block.ok.part holds23_51 0 1330 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part data23_49 279 3705) (Block.part data23_50 0 740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_49 279 3705 (by decide +kernel)) (Block.ok.part holds23_50 0 740 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part data23_47 3830 154) (Block.add data23_48 (Block.part data23_49 0 279)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_47 3830 154 (by decide +kernel)) (Block.ok.add holds23_48 (Block.ok.part holds23_49 0 279 (by decide +kernel))))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part data23_46 3384 600) (Block.part data23_47 0 3830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_46 3384 600 (by decide +kernel)) (Block.ok.part holds23_47 0 3830 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part data23_45 2955 1028) (Block.part data23_46 0 3384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_45 2955 1028 (by decide +kernel)) (Block.ok.part holds23_46 0 3384 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part data23_44 2577 1407) (Block.part data23_45 0 2955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_44 2577 1407 (by decide +kernel)) (Block.ok.part holds23_45 0 2955 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part data23_43 2311 1673) (Block.part data23_44 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_43 2311 1673 (by decide +kernel)) (Block.ok.part holds23_44 0 2577 (by decide +kernel)))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part data23_42 2032 1951) (Block.part data23_43 0 2311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_42 2032 1951 (by decide +kernel)) (Block.ok.part holds23_43 0 2311 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part data23_41 1736 2248) (Block.part data23_42 0 2032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_41 1736 2248 (by decide +kernel)) (Block.ok.part holds23_42 0 2032 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part data23_40 1378 2605) (Block.part data23_41 0 1736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_40 1378 2605 (by decide +kernel)) (Block.ok.part holds23_41 0 1736 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part data23_39 1063 2921) (Block.part data23_40 0 1378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_39 1063 2921 (by decide +kernel)) (Block.ok.part holds23_40 0 1378 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part data23_38 684 3300) (Block.part data23_39 0 1063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_38 684 3300 (by decide +kernel)) (Block.ok.part holds23_39 0 1063 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part data23_37 340 3643) (Block.part data23_38 0 684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_37 340 3643 (by decide +kernel)) (Block.ok.part holds23_38 0 684 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part data23_35 3876 108) (Block.add data23_36 (Block.part data23_37 0 340)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_35 3876 108 (by decide +kernel)) (Block.ok.add holds23_36 (Block.ok.part holds23_37 0 340 (by decide +kernel))))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_34 3435 548) (Block.part data23_35 0 3876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 3435 548 (by decide +kernel)) (Block.ok.part holds23_35 0 3876 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_33 3067 917) (Block.part data23_34 0 3435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 3067 917 (by decide +kernel)) (Block.ok.part holds23_34 0 3435 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_32 2768 1215) (Block.part data23_33 0 3067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 2768 1215 (by decide +kernel)) (Block.ok.part holds23_33 0 3067 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_31 2326 1658) (Block.part data23_32 0 2768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 2326 1658 (by decide +kernel)) (Block.ok.part holds23_32 0 2768 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_30 1919 2065) (Block.part data23_31 0 2326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 1919 2065 (by decide +kernel)) (Block.ok.part holds23_31 0 2326 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_29 1546 2437) (Block.part data23_30 0 1919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 1546 2437 (by decide +kernel)) (Block.ok.part holds23_30 0 1919 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_28 1254 2730) (Block.part data23_29 0 1546))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 1254 2730 (by decide +kernel)) (Block.ok.part holds23_29 0 1546 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_27 863 3121) (Block.part data23_28 0 1254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 863 3121 (by decide +kernel)) (Block.ok.part holds23_28 0 1254 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_26 571 3412) (Block.part data23_27 0 863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 571 3412 (by decide +kernel)) (Block.ok.part holds23_27 0 863 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_25 265 3719) (Block.part data23_26 0 571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 265 3719 (by decide +kernel)) (Block.ok.part holds23_26 0 571 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_23 3905 79) (Block.add data23_24 (Block.part data23_25 0 265)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 3905 79 (by decide +kernel)) (Block.ok.add holds23_24 (Block.ok.part holds23_25 0 265 (by decide +kernel))))
