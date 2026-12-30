module

public import PeakReview.Proofs.Press12.Part00210

/-! Terminal root 12. The kernel checks every transition on 145,262 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds30_18 : Block.ok 12 data30_18 :=
  Block.pass (b := (Block.add (Block.part data31_21 1928 2132) (Block.part data31_22 0 2647))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_21 1928 2132 (by decide +kernel)) (Block.ok.part holds31_22 0 2647 (by decide +kernel)))

theorem holds30_17 : Block.ok 12 data30_17 :=
  Block.pass (b := (Block.add (Block.part data31_20 1172 2888) (Block.part data31_21 0 1928))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_20 1172 2888 (by decide +kernel)) (Block.ok.part holds31_21 0 1928 (by decide +kernel)))

theorem holds30_16 : Block.ok 12 data30_16 :=
  Block.pass (b := (Block.add (Block.part data31_19 312 3748) (Block.part data31_20 0 1172))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_19 312 3748 (by decide +kernel)) (Block.ok.part holds31_20 0 1172 (by decide +kernel)))

theorem holds30_15 : Block.ok 12 data30_15 :=
  Block.pass (b := (Block.add (Block.part data31_17 3428 632) (Block.add data31_18 (Block.part data31_19 0 312)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_17 3428 632 (by decide +kernel)) (Block.ok.add holds31_18 (Block.ok.part holds31_19 0 312 (by decide +kernel))))

theorem holds30_14 : Block.ok 12 data30_14 :=
  Block.pass (b := (Block.add (Block.part data31_16 2540 1520) (Block.part data31_17 0 3428))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_16 2540 1520 (by decide +kernel)) (Block.ok.part holds31_17 0 3428 (by decide +kernel)))

theorem holds30_13 : Block.ok 12 data30_13 :=
  Block.pass (b := (Block.add (Block.part data31_15 1722 2338) (Block.part data31_16 0 2540))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_15 1722 2338 (by decide +kernel)) (Block.ok.part holds31_16 0 2540 (by decide +kernel)))

theorem holds30_12 : Block.ok 12 data30_12 :=
  Block.pass (b := (Block.add (Block.part data31_14 910 3150) (Block.part data31_15 0 1722))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_14 910 3150 (by decide +kernel)) (Block.ok.part holds31_15 0 1722 (by decide +kernel)))

theorem holds30_11 : Block.ok 12 data30_11 :=
  Block.pass (b := (Block.add (Block.part data31_13 191 3869) (Block.part data31_14 0 910))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_13 191 3869 (by decide +kernel)) (Block.ok.part holds31_14 0 910 (by decide +kernel)))

theorem holds30_10 : Block.ok 12 data30_10 :=
  Block.pass (b := (Block.add (Block.part data31_11 3527 533) (Block.add data31_12 (Block.part data31_13 0 191)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_11 3527 533 (by decide +kernel)) (Block.ok.add holds31_12 (Block.ok.part holds31_13 0 191 (by decide +kernel))))

theorem holds30_9 : Block.ok 12 data30_9 :=
  Block.pass (b := (Block.add (Block.part data31_10 2666 1394) (Block.part data31_11 0 3527))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_10 2666 1394 (by decide +kernel)) (Block.ok.part holds31_11 0 3527 (by decide +kernel)))

theorem holds30_8 : Block.ok 12 data30_8 :=
  Block.pass (b := (Block.add (Block.part data31_9 1790 2269) (Block.part data31_10 0 2666))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_9 1790 2269 (by decide +kernel)) (Block.ok.part holds31_10 0 2666 (by decide +kernel)))

theorem holds30_7 : Block.ok 12 data30_7 :=
  Block.pass (b := (Block.add (Block.part data31_8 1040 3020) (Block.part data31_9 0 1790))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_8 1040 3020 (by decide +kernel)) (Block.ok.part holds31_9 0 1790 (by decide +kernel)))

theorem holds30_6 : Block.ok 12 data30_6 :=
  Block.pass (b := (Block.add (Block.part data31_7 511 3549) (Block.part data31_8 0 1040))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_7 511 3549 (by decide +kernel)) (Block.ok.part holds31_8 0 1040 (by decide +kernel)))

theorem holds30_5 : Block.ok 12 data30_5 :=
  Block.pass (b := (Block.add (Block.part data31_5 3825 235) (Block.add data31_6 (Block.part data31_7 0 511)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_5 3825 235 (by decide +kernel)) (Block.ok.add holds31_6 (Block.ok.part holds31_7 0 511 (by decide +kernel))))

theorem holds30_4 : Block.ok 12 data30_4 :=
  Block.pass (b := (Block.add (Block.part data31_4 3006 1054) (Block.part data31_5 0 3825))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_4 3006 1054 (by decide +kernel)) (Block.ok.part holds31_5 0 3825 (by decide +kernel)))

theorem holds30_3 : Block.ok 12 data30_3 :=
  Block.pass (b := (Block.add (Block.part data31_3 2243 1817) (Block.part data31_4 0 3006))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_3 2243 1817 (by decide +kernel)) (Block.ok.part holds31_4 0 3006 (by decide +kernel)))

theorem holds30_2 : Block.ok 12 data30_2 :=
  Block.pass (b := (Block.add (Block.part data31_2 1462 2598) (Block.part data31_3 0 2243))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_2 1462 2598 (by decide +kernel)) (Block.ok.part holds31_3 0 2243 (by decide +kernel)))

theorem holds30_1 : Block.ok 12 data30_1 :=
  Block.pass (b := (Block.add (Block.part data31_1 752 3308) (Block.part data31_2 0 1462))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_1 752 3308 (by decide +kernel)) (Block.ok.part holds31_2 0 1462 (by decide +kernel)))

theorem holds30_0 : Block.ok 12 data30_0 :=
  Block.pass (b := (Block.add data31_0 (Block.part data31_1 0 752))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds31_0 (Block.ok.part holds31_1 0 752 (by decide +kernel)))

theorem holds29_50 : Block.ok 12 data29_50 :=
  Block.pass (b := (Block.add (Block.part data30_59 3163 883) data30_60)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_59 3163 883 (by decide +kernel)) holds30_60)

theorem holds29_49 : Block.ok 12 data29_49 :=
  Block.pass (b := (Block.add (Block.part data30_58 2309 1736) (Block.part data30_59 0 3163))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_58 2309 1736 (by decide +kernel)) (Block.ok.part holds30_59 0 3163 (by decide +kernel)))

theorem holds29_48 : Block.ok 12 data29_48 :=
  Block.pass (b := (Block.add (Block.part data30_57 1375 2671) (Block.part data30_58 0 2309))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_57 1375 2671 (by decide +kernel)) (Block.ok.part holds30_58 0 2309 (by decide +kernel)))

theorem holds29_47 : Block.ok 12 data29_47 :=
  Block.pass (b := (Block.add (Block.part data30_56 406 3640) (Block.part data30_57 0 1375))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_56 406 3640 (by decide +kernel)) (Block.ok.part holds30_57 0 1375 (by decide +kernel)))

theorem holds29_46 : Block.ok 12 data29_46 :=
  Block.pass (b := (Block.add (Block.part data30_54 3417 629) (Block.add data30_55 (Block.part data30_56 0 406)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_54 3417 629 (by decide +kernel)) (Block.ok.add holds30_55 (Block.ok.part holds30_56 0 406 (by decide +kernel))))

theorem holds29_45 : Block.ok 12 data29_45 :=
  Block.pass (b := (Block.add (Block.part data30_53 2446 1599) (Block.part data30_54 0 3417))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_53 2446 1599 (by decide +kernel)) (Block.ok.part holds30_54 0 3417 (by decide +kernel)))

theorem holds29_44 : Block.ok 12 data29_44 :=
  Block.pass (b := (Block.add (Block.part data30_52 1570 2476) (Block.part data30_53 0 2446))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_52 1570 2476 (by decide +kernel)) (Block.ok.part holds30_53 0 2446 (by decide +kernel)))

theorem holds29_43 : Block.ok 12 data29_43 :=
  Block.pass (b := (Block.add (Block.part data30_51 734 3312) (Block.part data30_52 0 1570))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_51 734 3312 (by decide +kernel)) (Block.ok.part holds30_52 0 1570 (by decide +kernel)))

theorem holds29_42 : Block.ok 12 data29_42 :=
  Block.pass (b := (Block.add (Block.part data30_49 3850 196) (Block.add data30_50 (Block.part data30_51 0 734)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_49 3850 196 (by decide +kernel)) (Block.ok.add holds30_50 (Block.ok.part holds30_51 0 734 (by decide +kernel))))

theorem holds29_41 : Block.ok 12 data29_41 :=
  Block.pass (b := (Block.add (Block.part data30_48 2975 1070) (Block.part data30_49 0 3850))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_48 2975 1070 (by decide +kernel)) (Block.ok.part holds30_49 0 3850 (by decide +kernel)))

theorem holds29_40 : Block.ok 12 data29_40 :=
  Block.pass (b := (Block.add (Block.part data30_47 2142 1904) (Block.part data30_48 0 2975))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_47 2142 1904 (by decide +kernel)) (Block.ok.part holds30_48 0 2975 (by decide +kernel)))

theorem holds29_39 : Block.ok 12 data29_39 :=
  Block.pass (b := (Block.add (Block.part data30_46 1252 2794) (Block.part data30_47 0 2142))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_46 1252 2794 (by decide +kernel)) (Block.ok.part holds30_47 0 2142 (by decide +kernel)))

theorem holds29_38 : Block.ok 12 data29_38 :=
  Block.pass (b := (Block.add (Block.part data30_45 204 3841) (Block.part data30_46 0 1252))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_45 204 3841 (by decide +kernel)) (Block.ok.part holds30_46 0 1252 (by decide +kernel)))

theorem holds29_37 : Block.ok 12 data29_37 :=
  Block.pass (b := (Block.add (Block.part data30_43 3277 768) (Block.add data30_44 (Block.part data30_45 0 204)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_43 3277 768 (by decide +kernel)) (Block.ok.add holds30_44 (Block.ok.part holds30_45 0 204 (by decide +kernel))))

theorem holds29_36 : Block.ok 12 data29_36 :=
  Block.pass (b := (Block.add (Block.part data30_42 2304 1742) (Block.part data30_43 0 3277))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_42 2304 1742 (by decide +kernel)) (Block.ok.part holds30_43 0 3277 (by decide +kernel)))

theorem holds29_35 : Block.ok 12 data29_35 :=
  Block.pass (b := (Block.add (Block.part data30_41 1448 2598) (Block.part data30_42 0 2304))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_41 1448 2598 (by decide +kernel)) (Block.ok.part holds30_42 0 2304 (by decide +kernel)))

theorem holds29_34 : Block.ok 12 data29_34 :=
  Block.pass (b := (Block.add (Block.part data30_40 594 3451) (Block.part data30_41 0 1448))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_40 594 3451 (by decide +kernel)) (Block.ok.part holds30_41 0 1448 (by decide +kernel)))
