module

public import PeakReview.Proofs.Edge16S069.Part00061

/-! Terminal root 16. The kernel checks every transition on 168,392 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 772 3203) (Block.part data18_3 0 1283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 772 3203 (by decide +kernel)) (Block.ok.part holds18_3 0 1283 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 316 3659) (Block.part data18_2 0 772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 316 3659 (by decide +kernel)) (Block.ok.part holds18_2 0 772 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 316 (by decide +kernel)))

theorem holds16_42 : Block.ok 16 data16_42 :=
  Block.pass (b := (Block.add (Block.part data17_52 2765 1223) data17_53)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_52 2765 1223 (by decide +kernel)) holds17_53)

theorem holds16_41 : Block.ok 16 data16_41 :=
  Block.pass (b := (Block.add (Block.part data17_51 1586 2401) (Block.part data17_52 0 2765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_51 1586 2401 (by decide +kernel)) (Block.ok.part holds17_52 0 2765 (by decide +kernel)))

theorem holds16_40 : Block.ok 16 data16_40 :=
  Block.pass (b := (Block.add (Block.part data17_50 417 3571) (Block.part data17_51 0 1586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_50 417 3571 (by decide +kernel)) (Block.ok.part holds17_51 0 1586 (by decide +kernel)))

theorem holds16_39 : Block.ok 16 data16_39 :=
  Block.pass (b := (Block.add (Block.part data17_48 3188 799) (Block.add data17_49 (Block.part data17_50 0 417)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_48 3188 799 (by decide +kernel)) (Block.ok.add holds17_49 (Block.ok.part holds17_50 0 417 (by decide +kernel))))

theorem holds16_38 : Block.ok 16 data16_38 :=
  Block.pass (b := (Block.add (Block.part data17_47 1928 2060) (Block.part data17_48 0 3188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_47 1928 2060 (by decide +kernel)) (Block.ok.part holds17_48 0 3188 (by decide +kernel)))

theorem holds16_37 : Block.ok 16 data16_37 :=
  Block.pass (b := (Block.add (Block.part data17_46 730 3258) (Block.part data17_47 0 1928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_46 730 3258 (by decide +kernel)) (Block.ok.part holds17_47 0 1928 (by decide +kernel)))

theorem holds16_36 : Block.ok 16 data16_36 :=
  Block.pass (b := (Block.add (Block.part data17_44 3409 579) (Block.add data17_45 (Block.part data17_46 0 730)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_44 3409 579 (by decide +kernel)) (Block.ok.add holds17_45 (Block.ok.part holds17_46 0 730 (by decide +kernel))))

theorem holds16_35 : Block.ok 16 data16_35 :=
  Block.pass (b := (Block.add (Block.part data17_43 2111 1877) (Block.part data17_44 0 3409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_43 2111 1877 (by decide +kernel)) (Block.ok.part holds17_44 0 3409 (by decide +kernel)))

theorem holds16_34 : Block.ok 16 data16_34 :=
  Block.pass (b := (Block.add (Block.part data17_42 814 3173) (Block.part data17_43 0 2111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_42 814 3173 (by decide +kernel)) (Block.ok.part holds17_43 0 2111 (by decide +kernel)))

theorem holds16_33 : Block.ok 16 data16_33 :=
  Block.pass (b := (Block.add (Block.part data17_40 3590 398) (Block.add data17_41 (Block.part data17_42 0 814)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_40 3590 398 (by decide +kernel)) (Block.ok.add holds17_41 (Block.ok.part holds17_42 0 814 (by decide +kernel))))

theorem holds16_32 : Block.ok 16 data16_32 :=
  Block.pass (b := (Block.add (Block.part data17_39 2333 1654) (Block.part data17_40 0 3590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_39 2333 1654 (by decide +kernel)) (Block.ok.part holds17_40 0 3590 (by decide +kernel)))

theorem holds16_31 : Block.ok 16 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_38 1201 2787) (Block.part data17_39 0 2333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_38 1201 2787 (by decide +kernel)) (Block.ok.part holds17_39 0 2333 (by decide +kernel)))

theorem holds16_30 : Block.ok 16 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_37 63 3925) (Block.part data17_38 0 1201))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_37 63 3925 (by decide +kernel)) (Block.ok.part holds17_38 0 1201 (by decide +kernel)))

theorem holds16_29 : Block.ok 16 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_35 3002 986) (Block.add data17_36 (Block.part data17_37 0 63)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 3002 986 (by decide +kernel)) (Block.ok.add holds17_36 (Block.ok.part holds17_37 0 63 (by decide +kernel))))

theorem holds16_28 : Block.ok 16 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_34 1811 2177) (Block.part data17_35 0 3002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_34 1811 2177 (by decide +kernel)) (Block.ok.part holds17_35 0 3002 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_33 658 3329) (Block.part data17_34 0 1811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 658 3329 (by decide +kernel)) (Block.ok.part holds17_34 0 1811 (by decide +kernel)))

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_31 3421 567) (Block.add data17_32 (Block.part data17_33 0 658)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 3421 567 (by decide +kernel)) (Block.ok.add holds17_32 (Block.ok.part holds17_33 0 658 (by decide +kernel))))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_30 2228 1759) (Block.part data17_31 0 3421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 2228 1759 (by decide +kernel)) (Block.ok.part holds17_31 0 3421 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_29 1176 2812) (Block.part data17_30 0 2228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 1176 2812 (by decide +kernel)) (Block.ok.part holds17_30 0 2228 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_28 116 3872) (Block.part data17_29 0 1176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 116 3872 (by decide +kernel)) (Block.ok.part holds17_29 0 1176 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_26 3122 866) (Block.add data17_27 (Block.part data17_28 0 116)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 3122 866 (by decide +kernel)) (Block.ok.add holds17_27 (Block.ok.part holds17_28 0 116 (by decide +kernel))))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_25 2103 1885) (Block.part data17_26 0 3122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 2103 1885 (by decide +kernel)) (Block.ok.part holds17_26 0 3122 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_24 1180 2807) (Block.part data17_25 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 1180 2807 (by decide +kernel)) (Block.ok.part holds17_25 0 2103 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_23 321 3667) (Block.part data17_24 0 1180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 321 3667 (by decide +kernel)) (Block.ok.part holds17_24 0 1180 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_21 3400 587) (Block.add data17_22 (Block.part data17_23 0 321)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 3400 587 (by decide +kernel)) (Block.ok.add holds17_22 (Block.ok.part holds17_23 0 321 (by decide +kernel))))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_20 2338 1650) (Block.part data17_21 0 3400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 2338 1650 (by decide +kernel)) (Block.ok.part holds17_21 0 3400 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_19 1330 2658) (Block.part data17_20 0 2338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1330 2658 (by decide +kernel)) (Block.ok.part holds17_20 0 2338 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_18 430 3557) (Block.part data17_19 0 1330))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 430 3557 (by decide +kernel)) (Block.ok.part holds17_19 0 1330 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_16 3440 548) (Block.add data17_17 (Block.part data17_18 0 430)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3440 548 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 430 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 2361 1626) (Block.part data17_16 0 3440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2361 1626 (by decide +kernel)) (Block.ok.part holds17_16 0 3440 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 1353 2635) (Block.part data17_15 0 2361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1353 2635 (by decide +kernel)) (Block.ok.part holds17_15 0 2361 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 331 3657) (Block.part data17_14 0 1353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 331 3657 (by decide +kernel)) (Block.ok.part holds17_14 0 1353 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_11 3412 576) (Block.add data17_12 (Block.part data17_13 0 331)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3412 576 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 331 (by decide +kernel))))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 2649 1339) (Block.part data17_11 0 3412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2649 1339 (by decide +kernel)) (Block.ok.part holds17_11 0 3412 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 1707 2280) (Block.part data17_10 0 2649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1707 2280 (by decide +kernel)) (Block.ok.part holds17_10 0 2649 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 927 3061) (Block.part data17_9 0 1707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 927 3061 (by decide +kernel)) (Block.ok.part holds17_9 0 1707 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 196 3792) (Block.part data17_8 0 927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 196 3792 (by decide +kernel)) (Block.ok.part holds17_8 0 927 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_5 3445 543) (Block.add data17_6 (Block.part data17_7 0 196)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3445 543 (by decide +kernel)) (Block.ok.add holds17_6 (Block.ok.part holds17_7 0 196 (by decide +kernel))))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 2558 1430) (Block.part data17_5 0 3445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 2558 1430 (by decide +kernel)) (Block.ok.part holds17_5 0 3445 (by decide +kernel)))
