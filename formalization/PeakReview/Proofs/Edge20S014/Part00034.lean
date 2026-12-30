module

public import PeakReview.Proofs.Edge20S014.Part00027

/-! Terminal root 20. The kernel checks every transition on 168,162 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_65 : Block.ok 20 data16_65 :=
  Block.pass (b := (Block.add (Block.part data17_71 3928 58) (Block.add data17_72 (Block.part data17_73 0 525)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_71 3928 58 (by decide +kernel)) (Block.ok.add holds17_72 (Block.ok.part holds17_73 0 525 (by decide +kernel))))

theorem holds16_64 : Block.ok 20 data16_64 :=
  Block.pass (b := (Block.add (Block.part data17_70 3399 587) (Block.part data17_71 0 3928))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_70 3399 587 (by decide +kernel)) (Block.ok.part holds17_71 0 3928 (by decide +kernel)))

theorem holds16_63 : Block.ok 20 data16_63 :=
  Block.pass (b := (Block.add (Block.part data17_69 2974 1012) (Block.part data17_70 0 3399))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_69 2974 1012 (by decide +kernel)) (Block.ok.part holds17_70 0 3399 (by decide +kernel)))

theorem holds16_62 : Block.ok 20 data16_62 :=
  Block.pass (b := (Block.add (Block.part data17_68 2541 1446) (Block.part data17_69 0 2974))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_68 2541 1446 (by decide +kernel)) (Block.ok.part holds17_69 0 2974 (by decide +kernel)))

theorem holds16_61 : Block.ok 20 data16_61 :=
  Block.pass (b := (Block.add (Block.part data17_67 2171 1815) (Block.part data17_68 0 2541))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_67 2171 1815 (by decide +kernel)) (Block.ok.part holds17_68 0 2541 (by decide +kernel)))

theorem holds16_60 : Block.ok 20 data16_60 :=
  Block.pass (b := (Block.add (Block.part data17_66 1876 2110) (Block.part data17_67 0 2171))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_66 1876 2110 (by decide +kernel)) (Block.ok.part holds17_67 0 2171 (by decide +kernel)))

theorem holds16_59 : Block.ok 20 data16_59 :=
  Block.pass (b := (Block.add (Block.part data17_65 1609 2377) (Block.part data17_66 0 1876))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_65 1609 2377 (by decide +kernel)) (Block.ok.part holds17_66 0 1876 (by decide +kernel)))

theorem holds16_58 : Block.ok 20 data16_58 :=
  Block.pass (b := (Block.add (Block.part data17_64 1261 2725) (Block.part data17_65 0 1609))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_64 1261 2725 (by decide +kernel)) (Block.ok.part holds17_65 0 1609 (by decide +kernel)))

theorem holds16_57 : Block.ok 20 data16_57 :=
  Block.pass (b := (Block.add (Block.part data17_63 876 3110) (Block.part data17_64 0 1261))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_63 876 3110 (by decide +kernel)) (Block.ok.part holds17_64 0 1261 (by decide +kernel)))

theorem holds16_56 : Block.ok 20 data16_56 :=
  Block.pass (b := (Block.add (Block.part data17_62 520 3467) (Block.part data17_63 0 876))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_62 520 3467 (by decide +kernel)) (Block.ok.part holds17_63 0 876 (by decide +kernel)))

theorem holds16_55 : Block.ok 20 data16_55 :=
  Block.pass (b := (Block.add (Block.part data17_61 203 3783) (Block.part data17_62 0 520))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_61 203 3783 (by decide +kernel)) (Block.ok.part holds17_62 0 520 (by decide +kernel)))

theorem holds16_54 : Block.ok 20 data16_54 :=
  Block.pass (b := (Block.add (Block.part data17_59 3686 300) (Block.add data17_60 (Block.part data17_61 0 203)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_59 3686 300 (by decide +kernel)) (Block.ok.add holds17_60 (Block.ok.part holds17_61 0 203 (by decide +kernel))))

theorem holds16_53 : Block.ok 20 data16_53 :=
  Block.pass (b := (Block.add (Block.part data17_58 3237 749) (Block.part data17_59 0 3686))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_58 3237 749 (by decide +kernel)) (Block.ok.part holds17_59 0 3686 (by decide +kernel)))

theorem holds16_52 : Block.ok 20 data16_52 :=
  Block.pass (b := (Block.add (Block.part data17_57 2755 1231) (Block.part data17_58 0 3237))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_57 2755 1231 (by decide +kernel)) (Block.ok.part holds17_58 0 3237 (by decide +kernel)))

theorem holds16_51 : Block.ok 20 data16_51 :=
  Block.pass (b := (Block.add (Block.part data17_56 2165 1822) (Block.part data17_57 0 2755))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_56 2165 1822 (by decide +kernel)) (Block.ok.part holds17_57 0 2755 (by decide +kernel)))

theorem holds16_50 : Block.ok 20 data16_50 :=
  Block.pass (b := (Block.add (Block.part data17_55 1474 2512) (Block.part data17_56 0 2165))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_55 1474 2512 (by decide +kernel)) (Block.ok.part holds17_56 0 2165 (by decide +kernel)))

theorem holds16_49 : Block.ok 20 data16_49 :=
  Block.pass (b := (Block.add (Block.part data17_54 736 3250) (Block.part data17_55 0 1474))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_54 736 3250 (by decide +kernel)) (Block.ok.part holds17_55 0 1474 (by decide +kernel)))

theorem holds16_48 : Block.ok 20 data16_48 :=
  Block.pass (b := (Block.add (Block.part data17_53 80 3906) (Block.part data17_54 0 736))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 80 3906 (by decide +kernel)) (Block.ok.part holds17_54 0 736 (by decide +kernel)))

theorem holds16_47 : Block.ok 20 data16_47 :=
  Block.pass (b := (Block.add (Block.part data17_51 3417 569) (Block.add data17_52 (Block.part data17_53 0 80)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_51 3417 569 (by decide +kernel)) (Block.ok.add holds17_52 (Block.ok.part holds17_53 0 80 (by decide +kernel))))

theorem holds16_46 : Block.ok 20 data16_46 :=
  Block.pass (b := (Block.add (Block.part data17_50 2763 1223) (Block.part data17_51 0 3417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 2763 1223 (by decide +kernel)) (Block.ok.part holds17_51 0 3417 (by decide +kernel)))

theorem holds16_45 : Block.ok 20 data16_45 :=
  Block.pass (b := (Block.add (Block.part data17_49 2123 1864) (Block.part data17_50 0 2763))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_49 2123 1864 (by decide +kernel)) (Block.ok.part holds17_50 0 2763 (by decide +kernel)))

theorem holds16_44 : Block.ok 20 data16_44 :=
  Block.pass (b := (Block.add (Block.part data17_48 1494 2492) (Block.part data17_49 0 2123))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_48 1494 2492 (by decide +kernel)) (Block.ok.part holds17_49 0 2123 (by decide +kernel)))

theorem holds16_43 : Block.ok 20 data16_43 :=
  Block.pass (b := (Block.add (Block.part data17_47 957 3029) (Block.part data17_48 0 1494))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_47 957 3029 (by decide +kernel)) (Block.ok.part holds17_48 0 1494 (by decide +kernel)))

theorem holds16_42 : Block.ok 20 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_46 293 3693) (Block.part data17_47 0 957))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 293 3693 (by decide +kernel)) (Block.ok.part holds17_47 0 957 (by decide +kernel)))

theorem holds16_41 : Block.ok 20 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_44 3562 424) (Block.add data17_45 (Block.part data17_46 0 293)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 3562 424 (by decide +kernel)) (Block.ok.add holds17_45 (Block.ok.part holds17_46 0 293 (by decide +kernel))))

theorem holds16_40 : Block.ok 20 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_43 3034 953) (Block.part data17_44 0 3562))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 3034 953 (by decide +kernel)) (Block.ok.part holds17_44 0 3562 (by decide +kernel)))

theorem holds16_39 : Block.ok 20 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_42 2626 1360) (Block.part data17_43 0 3034))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 2626 1360 (by decide +kernel)) (Block.ok.part holds17_43 0 3034 (by decide +kernel)))

theorem holds16_38 : Block.ok 20 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_41 2252 1734) (Block.part data17_42 0 2626))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 2252 1734 (by decide +kernel)) (Block.ok.part holds17_42 0 2626 (by decide +kernel)))

theorem holds16_37 : Block.ok 20 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_40 1805 2181) (Block.part data17_41 0 2252))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 1805 2181 (by decide +kernel)) (Block.ok.part holds17_41 0 2252 (by decide +kernel)))

theorem holds16_36 : Block.ok 20 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_39 1371 2615) (Block.part data17_40 0 1805))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 1371 2615 (by decide +kernel)) (Block.ok.part holds17_40 0 1805 (by decide +kernel)))

theorem holds16_35 : Block.ok 20 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_38 994 2992) (Block.part data17_39 0 1371))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 994 2992 (by decide +kernel)) (Block.ok.part holds17_39 0 1371 (by decide +kernel)))

theorem holds16_34 : Block.ok 20 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_37 650 3337) (Block.part data17_38 0 994))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 650 3337 (by decide +kernel)) (Block.ok.part holds17_38 0 994 (by decide +kernel)))

theorem holds16_33 : Block.ok 20 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_36 230 3756) (Block.part data17_37 0 650))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 230 3756 (by decide +kernel)) (Block.ok.part holds17_37 0 650 (by decide +kernel)))

theorem holds16_32 : Block.ok 20 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_34 3847 139) (Block.add data17_35 (Block.part data17_36 0 230)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 3847 139 (by decide +kernel)) (Block.ok.add holds17_35 (Block.ok.part holds17_36 0 230 (by decide +kernel))))

theorem holds16_31 : Block.ok 20 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_33 3521 465) (Block.part data17_34 0 3847))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 3521 465 (by decide +kernel)) (Block.ok.part holds17_34 0 3847 (by decide +kernel)))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_32 3172 814) (Block.part data17_33 0 3521))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 3172 814 (by decide +kernel)) (Block.ok.part holds17_33 0 3521 (by decide +kernel)))

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_31 2771 1216) (Block.part data17_32 0 3172))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 2771 1216 (by decide +kernel)) (Block.ok.part holds17_32 0 3172 (by decide +kernel)))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_30 2365 1621) (Block.part data17_31 0 2771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 2365 1621 (by decide +kernel)) (Block.ok.part holds17_31 0 2771 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_29 2068 1918) (Block.part data17_30 0 2365))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 2068 1918 (by decide +kernel)) (Block.ok.part holds17_30 0 2365 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_28 1904 2082) (Block.part data17_29 0 2068))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 1904 2082 (by decide +kernel)) (Block.ok.part holds17_29 0 2068 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_27 1616 2370) (Block.part data17_28 0 1904))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1616 2370 (by decide +kernel)) (Block.ok.part holds17_28 0 1904 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_26 1183 2803) (Block.part data17_27 0 1616))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 1183 2803 (by decide +kernel)) (Block.ok.part holds17_27 0 1616 (by decide +kernel)))
