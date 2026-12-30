module

public import PeakReview.Proofs.Press12.Part00168

/-! Terminal root 12. The kernel checks every transition on 147,133 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds33_50 : Block.ok 12 data33_50 :=
  Block.pass (b := (Block.add (Block.part data34_56 1448 2634) (Block.part data34_57 0 1764))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_56 1448 2634 (by decide +kernel)) (Block.ok.part holds34_57 0 1764 (by decide +kernel)))

theorem holds33_49 : Block.ok 12 data33_49 :=
  Block.pass (b := (Block.add (Block.part data34_55 1366 2717) (Block.part data34_56 0 1448))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_55 1366 2717 (by decide +kernel)) (Block.ok.part holds34_56 0 1448 (by decide +kernel)))

theorem holds33_48 : Block.ok 12 data33_48 :=
  Block.pass (b := (Block.add (Block.part data34_54 1037 3045) (Block.part data34_55 0 1366))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_54 1037 3045 (by decide +kernel)) (Block.ok.part holds34_55 0 1366 (by decide +kernel)))

theorem holds33_47 : Block.ok 12 data33_47 :=
  Block.pass (b := (Block.add (Block.part data34_53 728 3355) (Block.part data34_54 0 1037))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_53 728 3355 (by decide +kernel)) (Block.ok.part holds34_54 0 1037 (by decide +kernel)))

theorem holds33_46 : Block.ok 12 data33_46 :=
  Block.pass (b := (Block.add (Block.part data34_52 398 3684) (Block.part data34_53 0 728))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_52 398 3684 (by decide +kernel)) (Block.ok.part holds34_53 0 728 (by decide +kernel)))

theorem holds33_45 : Block.ok 12 data33_45 :=
  Block.pass (b := (Block.add (Block.part data34_50 3960 122) (Block.add data34_51 (Block.part data34_52 0 398)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_50 3960 122 (by decide +kernel)) (Block.ok.add holds34_51 (Block.ok.part holds34_52 0 398 (by decide +kernel))))

theorem holds33_44 : Block.ok 12 data33_44 :=
  Block.pass (b := (Block.add (Block.part data34_49 3320 763) (Block.part data34_50 0 3960))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_49 3320 763 (by decide +kernel)) (Block.ok.part holds34_50 0 3960 (by decide +kernel)))

theorem holds33_43 : Block.ok 12 data33_43 :=
  Block.pass (b := (Block.add (Block.part data34_48 2586 1496) (Block.part data34_49 0 3320))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_48 2586 1496 (by decide +kernel)) (Block.ok.part holds34_49 0 3320 (by decide +kernel)))

theorem holds33_42 : Block.ok 12 data33_42 :=
  Block.pass (b := (Block.add (Block.part data34_47 1848 2235) (Block.part data34_48 0 2586))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_47 1848 2235 (by decide +kernel)) (Block.ok.part holds34_48 0 2586 (by decide +kernel)))

theorem holds33_41 : Block.ok 12 data33_41 :=
  Block.pass (b := (Block.add (Block.part data34_46 1118 2964) (Block.part data34_47 0 1848))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_46 1118 2964 (by decide +kernel)) (Block.ok.part holds34_47 0 1848 (by decide +kernel)))

theorem holds33_40 : Block.ok 12 data33_40 :=
  Block.pass (b := (Block.add (Block.part data34_45 391 3692) (Block.part data34_46 0 1118))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_45 391 3692 (by decide +kernel)) (Block.ok.part holds34_46 0 1118 (by decide +kernel)))

theorem holds33_39 : Block.ok 12 data33_39 :=
  Block.pass (b := (Block.add (Block.part data34_43 4015 68) (Block.add data34_44 (Block.part data34_45 0 391)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_43 4015 68 (by decide +kernel)) (Block.ok.add holds34_44 (Block.ok.part holds34_45 0 391 (by decide +kernel))))

theorem holds33_38 : Block.ok 12 data33_38 :=
  Block.pass (b := (Block.add (Block.part data34_42 3657 425) (Block.part data34_43 0 4015))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_42 3657 425 (by decide +kernel)) (Block.ok.part holds34_43 0 4015 (by decide +kernel)))

theorem holds33_37 : Block.ok 12 data33_37 :=
  Block.pass (b := (Block.add (Block.part data34_41 3320 763) (Block.part data34_42 0 3657))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_41 3320 763 (by decide +kernel)) (Block.ok.part holds34_42 0 3657 (by decide +kernel)))

theorem holds33_36 : Block.ok 12 data33_36 :=
  Block.pass (b := (Block.add (Block.part data34_40 2910 1172) (Block.part data34_41 0 3320))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_40 2910 1172 (by decide +kernel)) (Block.ok.part holds34_41 0 3320 (by decide +kernel)))

theorem holds33_35 : Block.ok 12 data33_35 :=
  Block.pass (b := (Block.add (Block.part data34_39 2548 1535) (Block.part data34_40 0 2910))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_39 2548 1535 (by decide +kernel)) (Block.ok.part holds34_40 0 2910 (by decide +kernel)))

theorem holds33_34 : Block.ok 12 data33_34 :=
  Block.pass (b := (Block.add (Block.part data34_38 2149 1933) (Block.part data34_39 0 2548))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_38 2149 1933 (by decide +kernel)) (Block.ok.part holds34_39 0 2548 (by decide +kernel)))

theorem holds33_33 : Block.ok 12 data33_33 :=
  Block.pass (b := (Block.add (Block.part data34_37 1838 2245) (Block.part data34_38 0 2149))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_37 1838 2245 (by decide +kernel)) (Block.ok.part holds34_38 0 2149 (by decide +kernel)))

theorem holds33_32 : Block.ok 12 data33_32 :=
  Block.pass (b := (Block.add (Block.part data34_36 1480 2602) (Block.part data34_37 0 1838))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_36 1480 2602 (by decide +kernel)) (Block.ok.part holds34_37 0 1838 (by decide +kernel)))

theorem holds33_31 : Block.ok 12 data33_31 :=
  Block.pass (b := (Block.add (Block.part data34_35 971 3112) (Block.part data34_36 0 1480))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_35 971 3112 (by decide +kernel)) (Block.ok.part holds34_36 0 1480 (by decide +kernel)))

theorem holds33_30 : Block.ok 12 data33_30 :=
  Block.pass (b := (Block.add (Block.part data34_34 435 3647) (Block.part data34_35 0 971))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_34 435 3647 (by decide +kernel)) (Block.ok.part holds34_35 0 971 (by decide +kernel)))

theorem holds33_29 : Block.ok 12 data33_29 :=
  Block.pass (b := (Block.add (Block.part data34_33 84 3999) (Block.part data34_34 0 435))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_33 84 3999 (by decide +kernel)) (Block.ok.part holds34_34 0 435 (by decide +kernel)))

theorem holds33_28 : Block.ok 12 data33_28 :=
  Block.pass (b := (Block.add (Block.part data34_31 3791 292) (Block.add data34_32 (Block.part data34_33 0 84)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_31 3791 292 (by decide +kernel)) (Block.ok.add holds34_32 (Block.ok.part holds34_33 0 84 (by decide +kernel))))

theorem holds33_27 : Block.ok 12 data33_27 :=
  Block.pass (b := (Block.add (Block.part data34_30 3350 732) (Block.part data34_31 0 3791))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_30 3350 732 (by decide +kernel)) (Block.ok.part holds34_31 0 3791 (by decide +kernel)))

theorem holds33_26 : Block.ok 12 data33_26 :=
  Block.pass (b := (Block.add (Block.part data34_29 2772 1311) (Block.part data34_30 0 3350))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_29 2772 1311 (by decide +kernel)) (Block.ok.part holds34_30 0 3350 (by decide +kernel)))

theorem holds33_25 : Block.ok 12 data33_25 :=
  Block.pass (b := (Block.add (Block.part data34_28 2246 1836) (Block.part data34_29 0 2772))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_28 2246 1836 (by decide +kernel)) (Block.ok.part holds34_29 0 2772 (by decide +kernel)))

theorem holds33_24 : Block.ok 12 data33_24 :=
  Block.pass (b := (Block.add (Block.part data34_27 1722 2361) (Block.part data34_28 0 2246))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_27 1722 2361 (by decide +kernel)) (Block.ok.part holds34_28 0 2246 (by decide +kernel)))

theorem holds33_23 : Block.ok 12 data33_23 :=
  Block.pass (b := (Block.add (Block.part data34_26 1106 2976) (Block.part data34_27 0 1722))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_26 1106 2976 (by decide +kernel)) (Block.ok.part holds34_27 0 1722 (by decide +kernel)))

theorem holds33_22 : Block.ok 12 data33_22 :=
  Block.pass (b := (Block.add (Block.part data34_25 614 3469) (Block.part data34_26 0 1106))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_25 614 3469 (by decide +kernel)) (Block.ok.part holds34_26 0 1106 (by decide +kernel)))

theorem holds33_21 : Block.ok 12 data33_21 :=
  Block.pass (b := (Block.add (Block.part data34_24 124 3958) (Block.part data34_25 0 614))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_24 124 3958 (by decide +kernel)) (Block.ok.part holds34_25 0 614 (by decide +kernel)))

theorem holds33_20 : Block.ok 12 data33_20 :=
  Block.pass (b := (Block.add (Block.part data34_22 3665 417) (Block.add data34_23 (Block.part data34_24 0 124)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_22 3665 417 (by decide +kernel)) (Block.ok.add holds34_23 (Block.ok.part holds34_24 0 124 (by decide +kernel))))

theorem holds33_19 : Block.ok 12 data33_19 :=
  Block.pass (b := (Block.add (Block.part data34_21 3176 907) (Block.part data34_22 0 3665))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_21 3176 907 (by decide +kernel)) (Block.ok.part holds34_22 0 3665 (by decide +kernel)))

theorem holds33_18 : Block.ok 12 data33_18 :=
  Block.pass (b := (Block.add (Block.part data34_20 2680 1402) (Block.part data34_21 0 3176))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_20 2680 1402 (by decide +kernel)) (Block.ok.part holds34_21 0 3176 (by decide +kernel)))

theorem holds33_17 : Block.ok 12 data33_17 :=
  Block.pass (b := (Block.add (Block.part data34_19 2084 1999) (Block.part data34_20 0 2680))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_19 2084 1999 (by decide +kernel)) (Block.ok.part holds34_20 0 2680 (by decide +kernel)))

theorem holds33_16 : Block.ok 12 data33_16 :=
  Block.pass (b := (Block.add (Block.part data34_18 1533 2549) (Block.part data34_19 0 2084))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_18 1533 2549 (by decide +kernel)) (Block.ok.part holds34_19 0 2084 (by decide +kernel)))

theorem holds33_15 : Block.ok 12 data33_15 :=
  Block.pass (b := (Block.add (Block.part data34_17 1030 3053) (Block.part data34_18 0 1533))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_17 1030 3053 (by decide +kernel)) (Block.ok.part holds34_18 0 1533 (by decide +kernel)))
