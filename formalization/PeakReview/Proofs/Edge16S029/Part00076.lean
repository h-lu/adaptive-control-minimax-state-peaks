module

public import PeakReview.Proofs.Edge16S029.Part00069

/-! Terminal root 16. The kernel checks every transition on 168,777 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_36 2054 1970) (Block.part data18_37 0 3092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_36 2054 1970 (by decide +kernel)) (Block.ok.part holds18_37 0 3092 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_35 1004 3020) (Block.part data18_36 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 1004 3020 (by decide +kernel)) (Block.ok.part holds18_36 0 2054 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_33 3951 73) (Block.add data18_34 (Block.part data18_35 0 1004)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 3951 73 (by decide +kernel)) (Block.ok.add holds18_34 (Block.ok.part holds18_35 0 1004 (by decide +kernel))))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_32 2750 1274) (Block.part data18_33 0 3951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 2750 1274 (by decide +kernel)) (Block.ok.part holds18_33 0 3951 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_31 1666 2358) (Block.part data18_32 0 2750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 1666 2358 (by decide +kernel)) (Block.ok.part holds18_32 0 2750 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_30 584 3440) (Block.part data18_31 0 1666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 584 3440 (by decide +kernel)) (Block.ok.part holds18_31 0 1666 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_28 3458 566) (Block.add data18_29 (Block.part data18_30 0 584)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_28 3458 566 (by decide +kernel)) (Block.ok.add holds18_29 (Block.ok.part holds18_30 0 584 (by decide +kernel))))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_27 2318 1706) (Block.part data18_28 0 3458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 2318 1706 (by decide +kernel)) (Block.ok.part holds18_28 0 3458 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_26 1183 2841) (Block.part data18_27 0 2318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 1183 2841 (by decide +kernel)) (Block.ok.part holds18_27 0 2318 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_25 144 3880) (Block.part data18_26 0 1183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 144 3880 (by decide +kernel)) (Block.ok.part holds18_26 0 1183 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 3113 911) (Block.add data18_24 (Block.part data18_25 0 144)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3113 911 (by decide +kernel)) (Block.ok.add holds18_24 (Block.ok.part holds18_25 0 144 (by decide +kernel))))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 2059 1965) (Block.part data18_23 0 3113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2059 1965 (by decide +kernel)) (Block.ok.part holds18_23 0 3113 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 1040 2984) (Block.part data18_22 0 2059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1040 2984 (by decide +kernel)) (Block.ok.part holds18_22 0 2059 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 142 3882) (Block.part data18_21 0 1040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 142 3882 (by decide +kernel)) (Block.ok.part holds18_21 0 1040 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 3134 890) (Block.add data18_19 (Block.part data18_20 0 142)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3134 890 (by decide +kernel)) (Block.ok.add holds18_19 (Block.ok.part holds18_20 0 142 (by decide +kernel))))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 2171 1853) (Block.part data18_18 0 3134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2171 1853 (by decide +kernel)) (Block.ok.part holds18_18 0 3134 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 1217 2807) (Block.part data18_17 0 2171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1217 2807 (by decide +kernel)) (Block.ok.part holds18_17 0 2171 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 228 3796) (Block.part data18_16 0 1217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 228 3796 (by decide +kernel)) (Block.ok.part holds18_16 0 1217 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 3204 820) (Block.add data18_14 (Block.part data18_15 0 228)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3204 820 (by decide +kernel)) (Block.ok.add holds18_14 (Block.ok.part holds18_15 0 228 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 2086 1938) (Block.part data18_13 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2086 1938 (by decide +kernel)) (Block.ok.part holds18_13 0 3204 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 961 3063) (Block.part data18_12 0 2086))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 961 3063 (by decide +kernel)) (Block.ok.part holds18_12 0 2086 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 3 4021) (Block.part data18_11 0 961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 3 4021 (by decide +kernel)) (Block.ok.part holds18_11 0 961 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 3023 1001) (Block.add data18_9 (Block.part data18_10 0 3)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3023 1001 (by decide +kernel)) (Block.ok.add holds18_9 (Block.ok.part holds18_10 0 3 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 2105 1919) (Block.part data18_8 0 3023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2105 1919 (by decide +kernel)) (Block.ok.part holds18_8 0 3023 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 1129 2895) (Block.part data18_7 0 2105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1129 2895 (by decide +kernel)) (Block.ok.part holds18_7 0 2105 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 97 3927) (Block.part data18_6 0 1129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 97 3927 (by decide +kernel)) (Block.ok.part holds18_6 0 1129 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3226 798) (Block.add data18_4 (Block.part data18_5 0 97)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3226 798 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 97 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2159 1865) (Block.part data18_3 0 3226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2159 1865 (by decide +kernel)) (Block.ok.part holds18_3 0 3226 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1108 2916) (Block.part data18_2 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1108 2916 (by decide +kernel)) (Block.ok.part holds18_2 0 2159 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1108 (by decide +kernel)))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_39 2919 1098) data17_40)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 2919 1098 (by decide +kernel)) holds17_40)

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_38 1630 2386) (Block.part data17_39 0 2919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 1630 2386 (by decide +kernel)) (Block.ok.part holds17_39 0 2919 (by decide +kernel)))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_37 226 3791) (Block.part data17_38 0 1630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 226 3791 (by decide +kernel)) (Block.ok.part holds17_38 0 1630 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_35 2929 1088) (Block.add data17_36 (Block.part data17_37 0 226)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 2929 1088 (by decide +kernel)) (Block.ok.add holds17_36 (Block.ok.part holds17_37 0 226 (by decide +kernel))))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_34 1410 2606) (Block.part data17_35 0 2929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 1410 2606 (by decide +kernel)) (Block.ok.part holds17_35 0 2929 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_32 4008 8) (Block.add data17_33 (Block.part data17_34 0 1410)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 4008 8 (by decide +kernel)) (Block.ok.add holds17_33 (Block.ok.part holds17_34 0 1410 (by decide +kernel))))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_31 2624 1393) (Block.part data17_32 0 4008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 2624 1393 (by decide +kernel)) (Block.ok.part holds17_32 0 4008 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_30 1127 2889) (Block.part data17_31 0 2624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 1127 2889 (by decide +kernel)) (Block.ok.part holds17_31 0 2624 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 3802 214) (Block.add data17_29 (Block.part data17_30 0 1127)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 3802 214 (by decide +kernel)) (Block.ok.add holds17_29 (Block.ok.part holds17_30 0 1127 (by decide +kernel))))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 2308 1709) (Block.part data17_28 0 3802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 2308 1709 (by decide +kernel)) (Block.ok.part holds17_28 0 3802 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_26 827 3189) (Block.part data17_27 0 2308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 827 3189 (by decide +kernel)) (Block.ok.part holds17_27 0 2308 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_24 3366 650) (Block.add data17_25 (Block.part data17_26 0 827)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 3366 650 (by decide +kernel)) (Block.ok.add holds17_25 (Block.ok.part holds17_26 0 827 (by decide +kernel))))
