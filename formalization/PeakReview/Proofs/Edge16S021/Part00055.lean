module

public import PeakReview.Proofs.Edge16S021.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,017 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_7 335 3644) (Block.part data21_8 0 182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 335 3644 (by decide +kernel)) (Block.ok.part holds21_8 0 182 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_6 470 3509) (Block.part data21_7 0 335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 470 3509 (by decide +kernel)) (Block.ok.part holds21_7 0 335 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_5 510 3469) (Block.part data21_6 0 470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 510 3469 (by decide +kernel)) (Block.ok.part holds21_6 0 470 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 438 3541) (Block.part data21_5 0 510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 438 3541 (by decide +kernel)) (Block.ok.part holds21_5 0 510 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 396 3583) (Block.part data21_4 0 438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 396 3583 (by decide +kernel)) (Block.ok.part holds21_4 0 438 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 337 3642) (Block.part data21_3 0 396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 337 3642 (by decide +kernel)) (Block.ok.part holds21_3 0 396 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 215 3764) (Block.part data21_2 0 337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 215 3764 (by decide +kernel)) (Block.ok.part holds21_2 0 337 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 215 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.part data20_49 259 3703)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_49 259 3703 (by decide +kernel))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_48 498 3463) (Block.part data20_49 0 259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 498 3463 (by decide +kernel)) (Block.ok.part holds20_49 0 259 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_47 708 3253) (Block.part data20_48 0 498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 708 3253 (by decide +kernel)) (Block.ok.part holds20_48 0 498 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_46 840 3121) (Block.part data20_47 0 708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 840 3121 (by decide +kernel)) (Block.ok.part holds20_47 0 708 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_45 854 3107) (Block.part data20_46 0 840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 854 3107 (by decide +kernel)) (Block.ok.part holds20_46 0 840 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_44 875 3086) (Block.part data20_45 0 854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 875 3086 (by decide +kernel)) (Block.ok.part holds20_45 0 854 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_43 913 3048) (Block.part data20_44 0 875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 913 3048 (by decide +kernel)) (Block.ok.part holds20_44 0 875 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_42 816 3146) (Block.part data20_43 0 913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 816 3146 (by decide +kernel)) (Block.ok.part holds20_43 0 913 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_41 613 3348) (Block.part data20_42 0 816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 613 3348 (by decide +kernel)) (Block.ok.part holds20_42 0 816 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_40 241 3720) (Block.part data20_41 0 613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 241 3720 (by decide +kernel)) (Block.ok.part holds20_41 0 613 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_39 60 3901) (Block.part data20_40 0 241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 60 3901 (by decide +kernel)) (Block.ok.part holds20_40 0 241 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_38 66 3895) (Block.part data20_39 0 60))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 66 3895 (by decide +kernel)) (Block.ok.part holds20_39 0 60 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_37 68 3893) (Block.part data20_38 0 66))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 68 3893 (by decide +kernel)) (Block.ok.part holds20_38 0 66 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_36 28 3933) (Block.part data20_37 0 68))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 28 3933 (by decide +kernel)) (Block.ok.part holds20_37 0 68 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_34 3889 72) (Block.add data20_35 (Block.part data20_36 0 28)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 3889 72 (by decide +kernel)) (Block.ok.add holds20_35 (Block.ok.part holds20_36 0 28 (by decide +kernel))))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_33 3678 283) (Block.part data20_34 0 3889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 3678 283 (by decide +kernel)) (Block.ok.part holds20_34 0 3889 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_32 3343 618) (Block.part data20_33 0 3678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 3343 618 (by decide +kernel)) (Block.ok.part holds20_33 0 3678 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_31 2951 1010) (Block.part data20_32 0 3343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 2951 1010 (by decide +kernel)) (Block.ok.part holds20_32 0 3343 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_30 2722 1239) (Block.part data20_31 0 2951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 2722 1239 (by decide +kernel)) (Block.ok.part holds20_31 0 2951 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_29 2373 1588) (Block.part data20_30 0 2722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 2373 1588 (by decide +kernel)) (Block.ok.part holds20_30 0 2722 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_28 2126 1836) (Block.part data20_29 0 2373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 2126 1836 (by decide +kernel)) (Block.ok.part holds20_29 0 2373 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_27 1894 2067) (Block.part data20_28 0 2126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 1894 2067 (by decide +kernel)) (Block.ok.part holds20_28 0 2126 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_26 1696 2265) (Block.part data20_27 0 1894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 1696 2265 (by decide +kernel)) (Block.ok.part holds20_27 0 1894 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_25 1350 2611) (Block.part data20_26 0 1696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 1350 2611 (by decide +kernel)) (Block.ok.part holds20_26 0 1696 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_24 1040 2921) (Block.part data20_25 0 1350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 1040 2921 (by decide +kernel)) (Block.ok.part holds20_25 0 1350 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_23 650 3311) (Block.part data20_24 0 1040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 650 3311 (by decide +kernel)) (Block.ok.part holds20_24 0 1040 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_22 210 3751) (Block.part data20_23 0 650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 210 3751 (by decide +kernel)) (Block.ok.part holds20_23 0 650 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_20 3684 277) (Block.add data20_21 (Block.part data20_22 0 210)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3684 277 (by decide +kernel)) (Block.ok.add holds20_21 (Block.ok.part holds20_22 0 210 (by decide +kernel))))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_19 3052 909) (Block.part data20_20 0 3684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 3052 909 (by decide +kernel)) (Block.ok.part holds20_20 0 3684 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_18 2530 1431) (Block.part data20_19 0 3052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 2530 1431 (by decide +kernel)) (Block.ok.part holds20_19 0 3052 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_17 2053 1908) (Block.part data20_18 0 2530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 2053 1908 (by decide +kernel)) (Block.ok.part holds20_18 0 2530 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_16 1647 2314) (Block.part data20_17 0 2053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1647 2314 (by decide +kernel)) (Block.ok.part holds20_17 0 2053 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_15 1278 2683) (Block.part data20_16 0 1647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1278 2683 (by decide +kernel)) (Block.ok.part holds20_16 0 1647 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_14 825 3137) (Block.part data20_15 0 1278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 825 3137 (by decide +kernel)) (Block.ok.part holds20_15 0 1278 (by decide +kernel)))
