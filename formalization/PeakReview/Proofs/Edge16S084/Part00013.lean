module

public import PeakReview.Proofs.Edge16S084.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,587 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_70 : Block.ok 16 data21_70 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S005.data0_7 1248 2580) (Block.part Edge16S084S005.data0_8 0 1612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S005.holds0_7 1248 2580 (by decide +kernel)) (Block.ok.part Edge16S084S005.holds0_8 0 1612 (by decide +kernel)))

theorem holds21_69 : Block.ok 16 data21_69 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S005.data0_6 751 3077) (Block.part Edge16S084S005.data0_7 0 1248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S005.holds0_6 751 3077 (by decide +kernel)) (Block.ok.part Edge16S084S005.holds0_7 0 1248 (by decide +kernel)))

theorem holds21_68 : Block.ok 16 data21_68 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S005.data0_5 360 3468) (Block.part Edge16S084S005.data0_6 0 751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S005.holds0_5 360 3468 (by decide +kernel)) (Block.ok.part Edge16S084S005.holds0_6 0 751 (by decide +kernel)))

theorem holds21_67 : Block.ok 16 data21_67 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S005.data0_3 3703 125) (Block.add Edge16S084S005.data0_4 (Block.part Edge16S084S005.data0_5 0 360)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S005.holds0_3 3703 125 (by decide +kernel)) (Block.ok.add Edge16S084S005.holds0_4 (Block.ok.part Edge16S084S005.holds0_5 0 360 (by decide +kernel))))

theorem holds21_66 : Block.ok 16 data21_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S005.data0_2 3353 475) (Block.part Edge16S084S005.data0_3 0 3703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S005.holds0_2 3353 475 (by decide +kernel)) (Block.ok.part Edge16S084S005.holds0_3 0 3703 (by decide +kernel)))

theorem holds21_65 : Block.ok 16 data21_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S005.data0_1 3015 813) (Block.part Edge16S084S005.data0_2 0 3353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S005.holds0_1 3015 813 (by decide +kernel)) (Block.ok.part Edge16S084S005.holds0_2 0 3353 (by decide +kernel)))

theorem holds21_64 : Block.ok 16 data21_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S005.data0_0 2656 1172) (Block.part Edge16S084S005.data0_1 0 3015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S005.holds0_0 2656 1172 (by decide +kernel)) (Block.ok.part Edge16S084S005.holds0_1 0 3015 (by decide +kernel)))

theorem holds21_63 : Block.ok 16 data21_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S004.data0_12 2276 1553) (Block.part Edge16S084S005.data0_0 0 2656))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S004.holds0_12 2276 1553 (by decide +kernel)) (Block.ok.part Edge16S084S005.holds0_0 0 2656 (by decide +kernel)))

theorem holds21_62 : Block.ok 16 data21_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S004.data0_11 1869 1959) (Block.part Edge16S084S004.data0_12 0 2276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S004.holds0_11 1869 1959 (by decide +kernel)) (Block.ok.part Edge16S084S004.holds0_12 0 2276 (by decide +kernel)))

theorem holds21_61 : Block.ok 16 data21_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S004.data0_10 1477 2351) (Block.part Edge16S084S004.data0_11 0 1869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S004.holds0_10 1477 2351 (by decide +kernel)) (Block.ok.part Edge16S084S004.holds0_11 0 1869 (by decide +kernel)))

theorem holds21_60 : Block.ok 16 data21_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S004.data0_9 1085 2743) (Block.part Edge16S084S004.data0_10 0 1477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S004.holds0_9 1085 2743 (by decide +kernel)) (Block.ok.part Edge16S084S004.holds0_10 0 1477 (by decide +kernel)))

theorem holds21_59 : Block.ok 16 data21_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S004.data0_8 726 3102) (Block.part Edge16S084S004.data0_9 0 1085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S004.holds0_8 726 3102 (by decide +kernel)) (Block.ok.part Edge16S084S004.holds0_9 0 1085 (by decide +kernel)))

theorem holds21_58 : Block.ok 16 data21_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S004.data0_7 381 3447) (Block.part Edge16S084S004.data0_8 0 726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S004.holds0_7 381 3447 (by decide +kernel)) (Block.ok.part Edge16S084S004.holds0_8 0 726 (by decide +kernel)))

theorem holds21_57 : Block.ok 16 data21_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S004.data0_5 3788 40) (Block.add Edge16S084S004.data0_6 (Block.part Edge16S084S004.data0_7 0 381)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S004.holds0_5 3788 40 (by decide +kernel)) (Block.ok.add Edge16S084S004.holds0_6 (Block.ok.part Edge16S084S004.holds0_7 0 381 (by decide +kernel))))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S004.data0_4 3461 367) (Block.part Edge16S084S004.data0_5 0 3788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S004.holds0_4 3461 367 (by decide +kernel)) (Block.ok.part Edge16S084S004.holds0_5 0 3788 (by decide +kernel)))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S004.data0_3 3128 700) (Block.part Edge16S084S004.data0_4 0 3461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S004.holds0_3 3128 700 (by decide +kernel)) (Block.ok.part Edge16S084S004.holds0_4 0 3461 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S004.data0_2 2778 1050) (Block.part Edge16S084S004.data0_3 0 3128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S004.holds0_2 2778 1050 (by decide +kernel)) (Block.ok.part Edge16S084S004.holds0_3 0 3128 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S004.data0_1 2397 1431) (Block.part Edge16S084S004.data0_2 0 2778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S004.holds0_1 2397 1431 (by decide +kernel)) (Block.ok.part Edge16S084S004.holds0_2 0 2778 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S004.data0_0 2003 1825) (Block.part Edge16S084S004.data0_1 0 2397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S004.holds0_0 2003 1825 (by decide +kernel)) (Block.ok.part Edge16S084S004.holds0_1 0 2397 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S003.data0_12 1446 2383) (Block.part Edge16S084S004.data0_0 0 2003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S003.holds0_12 1446 2383 (by decide +kernel)) (Block.ok.part Edge16S084S004.holds0_0 0 2003 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S003.data0_11 1050 2778) (Block.part Edge16S084S003.data0_12 0 1446))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S003.holds0_11 1050 2778 (by decide +kernel)) (Block.ok.part Edge16S084S003.holds0_12 0 1446 (by decide +kernel)))

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S003.data0_10 659 3169) (Block.part Edge16S084S003.data0_11 0 1050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S003.holds0_10 659 3169 (by decide +kernel)) (Block.ok.part Edge16S084S003.holds0_11 0 1050 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S003.data0_9 182 3646) (Block.part Edge16S084S003.data0_10 0 659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S003.holds0_9 182 3646 (by decide +kernel)) (Block.ok.part Edge16S084S003.holds0_10 0 659 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S003.data0_7 3514 314) (Block.add Edge16S084S003.data0_8 (Block.part Edge16S084S003.data0_9 0 182)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S003.holds0_7 3514 314 (by decide +kernel)) (Block.ok.add Edge16S084S003.holds0_8 (Block.ok.part Edge16S084S003.holds0_9 0 182 (by decide +kernel))))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S003.data0_6 3154 674) (Block.part Edge16S084S003.data0_7 0 3514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S003.holds0_6 3154 674 (by decide +kernel)) (Block.ok.part Edge16S084S003.holds0_7 0 3514 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S003.data0_5 2875 953) (Block.part Edge16S084S003.data0_6 0 3154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S003.holds0_5 2875 953 (by decide +kernel)) (Block.ok.part Edge16S084S003.holds0_6 0 3154 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S003.data0_4 2722 1106) (Block.part Edge16S084S003.data0_5 0 2875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S003.holds0_4 2722 1106 (by decide +kernel)) (Block.ok.part Edge16S084S003.holds0_5 0 2875 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S003.data0_3 2555 1273) (Block.part Edge16S084S003.data0_4 0 2722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S003.holds0_3 2555 1273 (by decide +kernel)) (Block.ok.part Edge16S084S003.holds0_4 0 2722 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S003.data0_2 2317 1511) (Block.part Edge16S084S003.data0_3 0 2555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S003.holds0_2 2317 1511 (by decide +kernel)) (Block.ok.part Edge16S084S003.holds0_3 0 2555 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S003.data0_1 2005 1823) (Block.part Edge16S084S003.data0_2 0 2317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S003.holds0_1 2005 1823 (by decide +kernel)) (Block.ok.part Edge16S084S003.holds0_2 0 2317 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S003.data0_0 1721 2107) (Block.part Edge16S084S003.data0_1 0 2005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S003.holds0_0 1721 2107 (by decide +kernel)) (Block.ok.part Edge16S084S003.holds0_1 0 2005 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_12 1343 2486) (Block.part Edge16S084S003.data0_0 0 1721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_12 1343 2486 (by decide +kernel)) (Block.ok.part Edge16S084S003.holds0_0 0 1721 (by decide +kernel)))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_11 1143 2685) (Block.part Edge16S084S002.data0_12 0 1343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_11 1143 2685 (by decide +kernel)) (Block.ok.part Edge16S084S002.holds0_12 0 1343 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_10 896 2932) (Block.part Edge16S084S002.data0_11 0 1143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_10 896 2932 (by decide +kernel)) (Block.ok.part Edge16S084S002.holds0_11 0 1143 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_9 742 3086) (Block.part Edge16S084S002.data0_10 0 896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_9 742 3086 (by decide +kernel)) (Block.ok.part Edge16S084S002.holds0_10 0 896 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_8 592 3236) (Block.part Edge16S084S002.data0_9 0 742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_8 592 3236 (by decide +kernel)) (Block.ok.part Edge16S084S002.holds0_9 0 742 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_7 606 3222) (Block.part Edge16S084S002.data0_8 0 592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_7 606 3222 (by decide +kernel)) (Block.ok.part Edge16S084S002.holds0_8 0 592 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_6 559 3270) (Block.part Edge16S084S002.data0_7 0 606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_6 559 3270 (by decide +kernel)) (Block.ok.part Edge16S084S002.holds0_7 0 606 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_5 458 3370) (Block.part Edge16S084S002.data0_6 0 559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_5 458 3370 (by decide +kernel)) (Block.ok.part Edge16S084S002.holds0_6 0 559 (by decide +kernel)))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_4 371 3457) (Block.part Edge16S084S002.data0_5 0 458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_4 371 3457 (by decide +kernel)) (Block.ok.part Edge16S084S002.holds0_5 0 458 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_3 151 3677) (Block.part Edge16S084S002.data0_4 0 371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_3 151 3677 (by decide +kernel)) (Block.ok.part Edge16S084S002.holds0_4 0 371 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S084S002.data0_2 76 3752) (Block.part Edge16S084S002.data0_3 0 151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S084S002.holds0_2 76 3752 (by decide +kernel)) (Block.ok.part Edge16S084S002.holds0_3 0 151 (by decide +kernel)))
