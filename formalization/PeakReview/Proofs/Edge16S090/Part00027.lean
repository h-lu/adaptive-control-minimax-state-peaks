module

public import PeakReview.Proofs.Edge16S090.Part00020

/-! Terminal root 16. The kernel checks every transition on 169,100 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 3932)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 3932 (by decide +kernel))

theorem holds23_55 : Block.ok 16 data23_55 :=
  Block.pass (b := (Block.add (Block.part data24_58 3725 261) data24_59)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_58 3725 261 (by decide +kernel)) holds24_59)

theorem holds23_54 : Block.ok 16 data23_54 :=
  Block.pass (b := (Block.add (Block.part data24_57 3638 347) (Block.part data24_58 0 3725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_57 3638 347 (by decide +kernel)) (Block.ok.part holds24_58 0 3725 (by decide +kernel)))

theorem holds23_53 : Block.ok 16 data23_53 :=
  Block.pass (b := (Block.add (Block.part data24_56 3514 472) (Block.part data24_57 0 3638))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_56 3514 472 (by decide +kernel)) (Block.ok.part holds24_57 0 3638 (by decide +kernel)))

theorem holds23_52 : Block.ok 16 data23_52 :=
  Block.pass (b := (Block.add (Block.part data24_55 3486 499) (Block.part data24_56 0 3514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_55 3486 499 (by decide +kernel)) (Block.ok.part holds24_56 0 3514 (by decide +kernel)))

theorem holds23_51 : Block.ok 16 data23_51 :=
  Block.pass (b := (Block.add (Block.part data24_54 3488 498) (Block.part data24_55 0 3486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_54 3488 498 (by decide +kernel)) (Block.ok.part holds24_55 0 3486 (by decide +kernel)))

theorem holds23_50 : Block.ok 16 data23_50 :=
  Block.pass (b := (Block.add (Block.part data24_53 3491 495) (Block.part data24_54 0 3488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_53 3491 495 (by decide +kernel)) (Block.ok.part holds24_54 0 3488 (by decide +kernel)))

theorem holds23_49 : Block.ok 16 data23_49 :=
  Block.pass (b := (Block.add (Block.part data24_52 3471 514) (Block.part data24_53 0 3491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_52 3471 514 (by decide +kernel)) (Block.ok.part holds24_53 0 3491 (by decide +kernel)))

theorem holds23_48 : Block.ok 16 data23_48 :=
  Block.pass (b := (Block.add (Block.part data24_51 3298 688) (Block.part data24_52 0 3471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_51 3298 688 (by decide +kernel)) (Block.ok.part holds24_52 0 3471 (by decide +kernel)))

theorem holds23_47 : Block.ok 16 data23_47 :=
  Block.pass (b := (Block.add (Block.part data24_50 3051 934) (Block.part data24_51 0 3298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_50 3051 934 (by decide +kernel)) (Block.ok.part holds24_51 0 3298 (by decide +kernel)))

theorem holds23_46 : Block.ok 16 data23_46 :=
  Block.pass (b := (Block.add (Block.part data24_49 2663 1323) (Block.part data24_50 0 3051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_49 2663 1323 (by decide +kernel)) (Block.ok.part holds24_50 0 3051 (by decide +kernel)))

theorem holds23_45 : Block.ok 16 data23_45 :=
  Block.pass (b := (Block.add (Block.part data24_48 2431 1554) (Block.part data24_49 0 2663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_48 2431 1554 (by decide +kernel)) (Block.ok.part holds24_49 0 2663 (by decide +kernel)))

theorem holds23_44 : Block.ok 16 data23_44 :=
  Block.pass (b := (Block.add (Block.part data24_47 2356 1630) (Block.part data24_48 0 2431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_47 2356 1630 (by decide +kernel)) (Block.ok.part holds24_48 0 2431 (by decide +kernel)))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part data24_46 2328 1658) (Block.part data24_47 0 2356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_46 2328 1658 (by decide +kernel)) (Block.ok.part holds24_47 0 2356 (by decide +kernel)))

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part data24_45 2067 1918) (Block.part data24_46 0 2328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_45 2067 1918 (by decide +kernel)) (Block.ok.part holds24_46 0 2328 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part data24_44 1800 2186) (Block.part data24_45 0 2067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_44 1800 2186 (by decide +kernel)) (Block.ok.part holds24_45 0 2067 (by decide +kernel)))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_43 1398 2587) (Block.part data24_44 0 1800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_43 1398 2587 (by decide +kernel)) (Block.ok.part holds24_44 0 1800 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_42 1173 2813) (Block.part data24_43 0 1398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_42 1173 2813 (by decide +kernel)) (Block.ok.part holds24_43 0 1398 (by decide +kernel)))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_41 999 2987) (Block.part data24_42 0 1173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_41 999 2987 (by decide +kernel)) (Block.ok.part holds24_42 0 1173 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_40 808 3177) (Block.part data24_41 0 999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_40 808 3177 (by decide +kernel)) (Block.ok.part holds24_41 0 999 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_39 569 3417) (Block.part data24_40 0 808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 569 3417 (by decide +kernel)) (Block.ok.part holds24_40 0 808 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_38 175 3810) (Block.part data24_39 0 569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 175 3810 (by decide +kernel)) (Block.ok.part holds24_39 0 569 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_36 3788 197) (Block.add data24_37 (Block.part data24_38 0 175)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 3788 197 (by decide +kernel)) (Block.ok.add holds24_37 (Block.ok.part holds24_38 0 175 (by decide +kernel))))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_35 3285 701) (Block.part data24_36 0 3788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 3285 701 (by decide +kernel)) (Block.ok.part holds24_36 0 3788 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_34 2958 1028) (Block.part data24_35 0 3285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 2958 1028 (by decide +kernel)) (Block.ok.part holds24_35 0 3285 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_33 2726 1259) (Block.part data24_34 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 2726 1259 (by decide +kernel)) (Block.ok.part holds24_34 0 2958 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_32 2399 1587) (Block.part data24_33 0 2726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 2399 1587 (by decide +kernel)) (Block.ok.part holds24_33 0 2726 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_31 2059 1926) (Block.part data24_32 0 2399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 2059 1926 (by decide +kernel)) (Block.ok.part holds24_32 0 2399 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_30 1621 2365) (Block.part data24_31 0 2059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 1621 2365 (by decide +kernel)) (Block.ok.part holds24_31 0 2059 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_29 1230 2756) (Block.part data24_30 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 1230 2756 (by decide +kernel)) (Block.ok.part holds24_30 0 1621 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_28 879 3106) (Block.part data24_29 0 1230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 879 3106 (by decide +kernel)) (Block.ok.part holds24_29 0 1230 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_27 645 3341) (Block.part data24_28 0 879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 645 3341 (by decide +kernel)) (Block.ok.part holds24_28 0 879 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_26 421 3564) (Block.part data24_27 0 645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 421 3564 (by decide +kernel)) (Block.ok.part holds24_27 0 645 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_25 89 3897) (Block.part data24_26 0 421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 89 3897 (by decide +kernel)) (Block.ok.part holds24_26 0 421 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_23 3756 230) (Block.add data24_24 (Block.part data24_25 0 89)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 3756 230 (by decide +kernel)) (Block.ok.add holds24_24 (Block.ok.part holds24_25 0 89 (by decide +kernel))))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_22 3422 564) (Block.part data24_23 0 3756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 3422 564 (by decide +kernel)) (Block.ok.part holds24_23 0 3756 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_21 3131 854) (Block.part data24_22 0 3422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 3131 854 (by decide +kernel)) (Block.ok.part holds24_22 0 3422 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_20 2901 1085) (Block.part data24_21 0 3131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 2901 1085 (by decide +kernel)) (Block.ok.part holds24_21 0 3131 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_19 2475 1510) (Block.part data24_20 0 2901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 2475 1510 (by decide +kernel)) (Block.ok.part holds24_20 0 2901 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_18 2070 1916) (Block.part data24_19 0 2475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 2070 1916 (by decide +kernel)) (Block.ok.part holds24_19 0 2475 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_17 1753 2233) (Block.part data24_18 0 2070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 1753 2233 (by decide +kernel)) (Block.ok.part holds24_18 0 2070 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_16 1351 2634) (Block.part data24_17 0 1753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 1351 2634 (by decide +kernel)) (Block.ok.part holds24_17 0 1753 (by decide +kernel)))
