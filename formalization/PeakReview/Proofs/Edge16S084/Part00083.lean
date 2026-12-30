module

public import PeakReview.Proofs.Edge16S084.Part00076

/-! Terminal root 16. The kernel checks every transition on 167,678 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_42 : Block.ok 16 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_56 742 3279) (Block.part data17_57 0 2449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_56 742 3279 (by decide +kernel)) (Block.ok.part holds17_57 0 2449 (by decide +kernel)))

theorem holds16_41 : Block.ok 16 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_54 3134 888) (Block.add data17_55 (Block.part data17_56 0 742)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_54 3134 888 (by decide +kernel)) (Block.ok.add holds17_55 (Block.ok.part holds17_56 0 742 (by decide +kernel))))

theorem holds16_40 : Block.ok 16 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_53 1576 2445) (Block.part data17_54 0 3134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_53 1576 2445 (by decide +kernel)) (Block.ok.part holds17_54 0 3134 (by decide +kernel)))

theorem holds16_39 : Block.ok 16 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_51 3967 54) (Block.add data17_52 (Block.part data17_53 0 1576)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_51 3967 54 (by decide +kernel)) (Block.ok.add holds17_52 (Block.ok.part holds17_53 0 1576 (by decide +kernel))))

theorem holds16_38 : Block.ok 16 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_50 2168 1854) (Block.part data17_51 0 3967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 2168 1854 (by decide +kernel)) (Block.ok.part holds17_51 0 3967 (by decide +kernel)))

theorem holds16_37 : Block.ok 16 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_49 628 3394) (Block.part data17_50 0 2168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_49 628 3394 (by decide +kernel)) (Block.ok.part holds17_50 0 2168 (by decide +kernel)))

theorem holds16_36 : Block.ok 16 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_47 3046 976) (Block.add data17_48 (Block.part data17_49 0 628)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_47 3046 976 (by decide +kernel)) (Block.ok.add holds17_48 (Block.ok.part holds17_49 0 628 (by decide +kernel))))

theorem holds16_35 : Block.ok 16 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_46 1440 2581) (Block.part data17_47 0 3046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 1440 2581 (by decide +kernel)) (Block.ok.part holds17_47 0 3046 (by decide +kernel)))

theorem holds16_34 : Block.ok 16 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_44 3838 184) (Block.add data17_45 (Block.part data17_46 0 1440)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 3838 184 (by decide +kernel)) (Block.ok.add holds17_45 (Block.ok.part holds17_46 0 1440 (by decide +kernel))))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_43 2267 1754) (Block.part data17_44 0 3838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 2267 1754 (by decide +kernel)) (Block.ok.part holds17_44 0 3838 (by decide +kernel)))

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_42 674 3348) (Block.part data17_43 0 2267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 674 3348 (by decide +kernel)) (Block.ok.part holds17_43 0 2267 (by decide +kernel)))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_40 3213 809) (Block.add data17_41 (Block.part data17_42 0 674)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 3213 809 (by decide +kernel)) (Block.ok.add holds17_41 (Block.ok.part holds17_42 0 674 (by decide +kernel))))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_39 1536 2486) (Block.part data17_40 0 3213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 1536 2486 (by decide +kernel)) (Block.ok.part holds17_40 0 3213 (by decide +kernel)))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_37 3840 182) (Block.add data17_38 (Block.part data17_39 0 1536)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 3840 182 (by decide +kernel)) (Block.ok.add holds17_38 (Block.ok.part holds17_39 0 1536 (by decide +kernel))))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_36 2444 1578) (Block.part data17_37 0 3840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 2444 1578 (by decide +kernel)) (Block.ok.part holds17_37 0 3840 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_35 757 3264) (Block.part data17_36 0 2444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 757 3264 (by decide +kernel)) (Block.ok.part holds17_36 0 2444 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_33 3368 653) (Block.add data17_34 (Block.part data17_35 0 757)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 3368 653 (by decide +kernel)) (Block.ok.add holds17_34 (Block.ok.part holds17_35 0 757 (by decide +kernel))))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_32 2067 1955) (Block.part data17_33 0 3368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 2067 1955 (by decide +kernel)) (Block.ok.part holds17_33 0 3368 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_31 636 3386) (Block.part data17_32 0 2067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 636 3386 (by decide +kernel)) (Block.ok.part holds17_32 0 2067 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_29 3218 804) (Block.add data17_30 (Block.part data17_31 0 636)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 3218 804 (by decide +kernel)) (Block.ok.add holds17_30 (Block.ok.part holds17_31 0 636 (by decide +kernel))))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 1998 2023) (Block.part data17_29 0 3218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 1998 2023 (by decide +kernel)) (Block.ok.part holds17_29 0 3218 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 542 3480) (Block.part data17_28 0 1998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 542 3480 (by decide +kernel)) (Block.ok.part holds17_28 0 1998 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_25 3177 844) (Block.add data17_26 (Block.part data17_27 0 542)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 3177 844 (by decide +kernel)) (Block.ok.add holds17_26 (Block.ok.part holds17_27 0 542 (by decide +kernel))))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_24 1938 2084) (Block.part data17_25 0 3177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 1938 2084 (by decide +kernel)) (Block.ok.part holds17_25 0 3177 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 607 3414) (Block.part data17_24 0 1938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 607 3414 (by decide +kernel)) (Block.ok.part holds17_24 0 1938 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_21 3453 569) (Block.add data17_22 (Block.part data17_23 0 607)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 3453 569 (by decide +kernel)) (Block.ok.add holds17_22 (Block.ok.part holds17_23 0 607 (by decide +kernel))))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 2125 1896) (Block.part data17_21 0 3453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 2125 1896 (by decide +kernel)) (Block.ok.part holds17_21 0 3453 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 955 3067) (Block.part data17_20 0 2125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 955 3067 (by decide +kernel)) (Block.ok.part holds17_20 0 2125 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 3862 159) (Block.add data17_18 (Block.part data17_19 0 955)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3862 159 (by decide +kernel)) (Block.ok.add holds17_18 (Block.ok.part holds17_19 0 955 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 2825 1197) (Block.part data17_17 0 3862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2825 1197 (by decide +kernel)) (Block.ok.part holds17_17 0 3862 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 1710 2311) (Block.part data17_16 0 2825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1710 2311 (by decide +kernel)) (Block.ok.part holds17_16 0 2825 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 673 3349) (Block.part data17_15 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 673 3349 (by decide +kernel)) (Block.ok.part holds17_15 0 1710 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 3753 268) (Block.add data17_13 (Block.part data17_14 0 673)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 3753 268 (by decide +kernel)) (Block.ok.add holds17_13 (Block.ok.part holds17_14 0 673 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 2410 1612) (Block.part data17_12 0 3753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 2410 1612 (by decide +kernel)) (Block.ok.part holds17_12 0 3753 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 1268 2753) (Block.part data17_11 0 2410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1268 2753 (by decide +kernel)) (Block.ok.part holds17_11 0 2410 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 222 3800) (Block.part data17_10 0 1268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 222 3800 (by decide +kernel)) (Block.ok.part holds17_10 0 1268 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 3106 915) (Block.add data17_8 (Block.part data17_9 0 222)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3106 915 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 222 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 2038 1984) (Block.part data17_7 0 3106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2038 1984 (by decide +kernel)) (Block.ok.part holds17_7 0 3106 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 1102 2919) (Block.part data17_6 0 2038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1102 2919 (by decide +kernel)) (Block.ok.part holds17_6 0 2038 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3977 45) (Block.add data17_4 (Block.part data17_5 0 1102)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3977 45 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 1102 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2721 1300) (Block.part data17_3 0 3977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2721 1300 (by decide +kernel)) (Block.ok.part holds17_3 0 3977 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1562 2460) (Block.part data17_2 0 2721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1562 2460 (by decide +kernel)) (Block.ok.part holds17_2 0 2721 (by decide +kernel)))
