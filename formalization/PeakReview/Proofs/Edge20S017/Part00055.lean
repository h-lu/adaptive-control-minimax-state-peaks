module

public import PeakReview.Proofs.Edge20S017.Part00048

/-! Terminal root 20. The kernel checks every transition on 168,750 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_48 : Block.ok 20 data16_48 :=
  Block.pass (b := (Block.add (Block.part data17_55 129 3844) (Block.part data17_56 0 192))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_55 129 3844 (by decide +kernel)) (Block.ok.part holds17_56 0 192 (by decide +kernel)))

theorem holds16_47 : Block.ok 20 data16_47 :=
  Block.pass (b := (Block.add (Block.part data17_54 190 3782) (Block.part data17_55 0 129))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_54 190 3782 (by decide +kernel)) (Block.ok.part holds17_55 0 129 (by decide +kernel)))

theorem holds16_46 : Block.ok 20 data16_46 :=
  Block.pass (b := (Block.add (Block.part data17_53 176 3797) (Block.part data17_54 0 190))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 176 3797 (by decide +kernel)) (Block.ok.part holds17_54 0 190 (by decide +kernel)))

theorem holds16_45 : Block.ok 20 data16_45 :=
  Block.pass (b := (Block.add (Block.part data17_51 3883 90) (Block.add data17_52 (Block.part data17_53 0 176)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_51 3883 90 (by decide +kernel)) (Block.ok.add holds17_52 (Block.ok.part holds17_53 0 176 (by decide +kernel))))

theorem holds16_44 : Block.ok 20 data16_44 :=
  Block.pass (b := (Block.add (Block.part data17_50 3645 327) (Block.part data17_51 0 3883))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 3645 327 (by decide +kernel)) (Block.ok.part holds17_51 0 3883 (by decide +kernel)))

theorem holds16_43 : Block.ok 20 data16_43 :=
  Block.pass (b := (Block.add (Block.part data17_49 3405 567) (Block.part data17_50 0 3645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_49 3405 567 (by decide +kernel)) (Block.ok.part holds17_50 0 3645 (by decide +kernel)))

theorem holds16_42 : Block.ok 20 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_48 3270 703) (Block.part data17_49 0 3405))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_48 3270 703 (by decide +kernel)) (Block.ok.part holds17_49 0 3405 (by decide +kernel)))

theorem holds16_41 : Block.ok 20 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_47 3045 927) (Block.part data17_48 0 3270))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_47 3045 927 (by decide +kernel)) (Block.ok.part holds17_48 0 3270 (by decide +kernel)))

theorem holds16_40 : Block.ok 20 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_46 2878 1095) (Block.part data17_47 0 3045))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 2878 1095 (by decide +kernel)) (Block.ok.part holds17_47 0 3045 (by decide +kernel)))

theorem holds16_39 : Block.ok 20 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_45 2521 1451) (Block.part data17_46 0 2878))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_45 2521 1451 (by decide +kernel)) (Block.ok.part holds17_46 0 2878 (by decide +kernel)))

theorem holds16_38 : Block.ok 20 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_44 2240 1733) (Block.part data17_45 0 2521))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 2240 1733 (by decide +kernel)) (Block.ok.part holds17_45 0 2521 (by decide +kernel)))

theorem holds16_37 : Block.ok 20 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_43 1871 2101) (Block.part data17_44 0 2240))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 1871 2101 (by decide +kernel)) (Block.ok.part holds17_44 0 2240 (by decide +kernel)))

theorem holds16_36 : Block.ok 20 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_42 1638 2334) (Block.part data17_43 0 1871))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 1638 2334 (by decide +kernel)) (Block.ok.part holds17_43 0 1871 (by decide +kernel)))

theorem holds16_35 : Block.ok 20 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_41 1344 2629) (Block.part data17_42 0 1638))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_41 1344 2629 (by decide +kernel)) (Block.ok.part holds17_42 0 1638 (by decide +kernel)))

theorem holds16_34 : Block.ok 20 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_40 1164 2808) (Block.part data17_41 0 1344))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 1164 2808 (by decide +kernel)) (Block.ok.part holds17_41 0 1344 (by decide +kernel)))

theorem holds16_33 : Block.ok 20 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_39 846 3127) (Block.part data17_40 0 1164))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 846 3127 (by decide +kernel)) (Block.ok.part holds17_40 0 1164 (by decide +kernel)))

theorem holds16_32 : Block.ok 20 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_38 527 3445) (Block.part data17_39 0 846))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 527 3445 (by decide +kernel)) (Block.ok.part holds17_39 0 846 (by decide +kernel)))

theorem holds16_31 : Block.ok 20 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_36 3925 47) (Block.add data17_37 (Block.part data17_38 0 527)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 3925 47 (by decide +kernel)) (Block.ok.add holds17_37 (Block.ok.part holds17_38 0 527 (by decide +kernel))))

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_35 3047 925) (Block.part data17_36 0 3925))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 3047 925 (by decide +kernel)) (Block.ok.part holds17_36 0 3925 (by decide +kernel)))

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_34 2294 1679) (Block.part data17_35 0 3047))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 2294 1679 (by decide +kernel)) (Block.ok.part holds17_35 0 3047 (by decide +kernel)))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_33 1661 2311) (Block.part data17_34 0 2294))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 1661 2311 (by decide +kernel)) (Block.ok.part holds17_34 0 2294 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_32 953 3020) (Block.part data17_33 0 1661))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 953 3020 (by decide +kernel)) (Block.ok.part holds17_33 0 1661 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_31 315 3657) (Block.part data17_32 0 953))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 315 3657 (by decide +kernel)) (Block.ok.part holds17_32 0 953 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_29 3678 294) (Block.add data17_30 (Block.part data17_31 0 315)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 3678 294 (by decide +kernel)) (Block.ok.add holds17_30 (Block.ok.part holds17_31 0 315 (by decide +kernel))))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_28 2973 999) (Block.part data17_29 0 3678))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 2973 999 (by decide +kernel)) (Block.ok.part holds17_29 0 3678 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_27 2132 1841) (Block.part data17_28 0 2973))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 2132 1841 (by decide +kernel)) (Block.ok.part holds17_28 0 2973 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_26 1258 2714) (Block.part data17_27 0 2132))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 1258 2714 (by decide +kernel)) (Block.ok.part holds17_27 0 2132 (by decide +kernel)))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_25 351 3622) (Block.part data17_26 0 1258))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 351 3622 (by decide +kernel)) (Block.ok.part holds17_26 0 1258 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_23 3318 655) (Block.add data17_24 (Block.part data17_25 0 351)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3318 655 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 351 (by decide +kernel))))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_22 2304 1668) (Block.part data17_23 0 3318))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 2304 1668 (by decide +kernel)) (Block.ok.part holds17_23 0 3318 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_21 1411 2561) (Block.part data17_22 0 2304))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 1411 2561 (by decide +kernel)) (Block.ok.part holds17_22 0 2304 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_20 585 3388) (Block.part data17_21 0 1411))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 585 3388 (by decide +kernel)) (Block.ok.part holds17_21 0 1411 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_18 3502 471) (Block.add data17_19 (Block.part data17_20 0 585)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 3502 471 (by decide +kernel)) (Block.ok.add holds17_19 (Block.ok.part holds17_20 0 585 (by decide +kernel))))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_17 2556 1416) (Block.part data17_18 0 3502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 2556 1416 (by decide +kernel)) (Block.ok.part holds17_18 0 3502 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_16 1731 2242) (Block.part data17_17 0 2556))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1731 2242 (by decide +kernel)) (Block.ok.part holds17_17 0 2556 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 860 3112) (Block.part data17_16 0 1731))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 860 3112 (by decide +kernel)) (Block.ok.part holds17_16 0 1731 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_13 3923 50) (Block.add data17_14 (Block.part data17_15 0 860)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 3923 50 (by decide +kernel)) (Block.ok.add holds17_14 (Block.ok.part holds17_15 0 860 (by decide +kernel))))

theorem holds16_11 : Block.ok 20 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_12 3044 928) (Block.part data17_13 0 3923))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3044 928 (by decide +kernel)) (Block.ok.part holds17_13 0 3923 (by decide +kernel)))

theorem holds16_10 : Block.ok 20 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 2325 1648) (Block.part data17_12 0 3044))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2325 1648 (by decide +kernel)) (Block.ok.part holds17_12 0 3044 (by decide +kernel)))

theorem holds16_9 : Block.ok 20 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 1549 2423) (Block.part data17_11 0 2325))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1549 2423 (by decide +kernel)) (Block.ok.part holds17_11 0 2325 (by decide +kernel)))

theorem holds16_8 : Block.ok 20 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 763 3210) (Block.part data17_10 0 1549))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 763 3210 (by decide +kernel)) (Block.ok.part holds17_10 0 1549 (by decide +kernel)))

theorem holds16_7 : Block.ok 20 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 22 3950) (Block.part data17_9 0 763))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 22 3950 (by decide +kernel)) (Block.ok.part holds17_9 0 763 (by decide +kernel)))
