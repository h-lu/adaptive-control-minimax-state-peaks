module

public import PeakReview.Proofs.Edge16S101.Part00051

/-! Terminal root 16. The kernel checks every transition on 168,334 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_37 : Block.ok 16 data17_37 :=
  Block.pass (b := (Block.add (Block.part data18_48 603 3395) (Block.part data18_49 0 2185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_48 603 3395 (by decide +kernel)) (Block.ok.part holds18_49 0 2185 (by decide +kernel)))

theorem holds17_36 : Block.ok 16 data17_36 :=
  Block.pass (b := (Block.add (Block.part data18_46 3050 949) (Block.add data18_47 (Block.part data18_48 0 603)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_46 3050 949 (by decide +kernel)) (Block.ok.add holds18_47 (Block.ok.part holds18_48 0 603 (by decide +kernel))))

theorem holds17_35 : Block.ok 16 data17_35 :=
  Block.pass (b := (Block.add (Block.part data18_45 1592 2406) (Block.part data18_46 0 3050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_45 1592 2406 (by decide +kernel)) (Block.ok.part holds18_46 0 3050 (by decide +kernel)))

theorem holds17_34 : Block.ok 16 data17_34 :=
  Block.pass (b := (Block.add (Block.part data18_44 256 3743) (Block.part data18_45 0 1592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_44 256 3743 (by decide +kernel)) (Block.ok.part holds18_45 0 1592 (by decide +kernel)))

theorem holds17_33 : Block.ok 16 data17_33 :=
  Block.pass (b := (Block.add (Block.part data18_42 2699 1299) (Block.add data18_43 (Block.part data18_44 0 256)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_42 2699 1299 (by decide +kernel)) (Block.ok.add holds18_43 (Block.ok.part holds18_44 0 256 (by decide +kernel))))

theorem holds17_32 : Block.ok 16 data17_32 :=
  Block.pass (b := (Block.add (Block.part data18_41 1244 2755) (Block.part data18_42 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_41 1244 2755 (by decide +kernel)) (Block.ok.part holds18_42 0 2699 (by decide +kernel)))

theorem holds17_31 : Block.ok 16 data17_31 :=
  Block.pass (b := (Block.add (Block.part data18_39 3610 389) (Block.add data18_40 (Block.part data18_41 0 1244)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_39 3610 389 (by decide +kernel)) (Block.ok.add holds18_40 (Block.ok.part holds18_41 0 1244 (by decide +kernel))))

theorem holds17_30 : Block.ok 16 data17_30 :=
  Block.pass (b := (Block.add (Block.part data18_38 2101 1898) (Block.part data18_39 0 3610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 2101 1898 (by decide +kernel)) (Block.ok.part holds18_39 0 3610 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_37 564 3434) (Block.part data18_38 0 2101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 564 3434 (by decide +kernel)) (Block.ok.part holds18_38 0 2101 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_35 3127 872) (Block.add data18_36 (Block.part data18_37 0 564)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 3127 872 (by decide +kernel)) (Block.ok.add holds18_36 (Block.ok.part holds18_37 0 564 (by decide +kernel))))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_34 1640 2358) (Block.part data18_35 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1640 2358 (by decide +kernel)) (Block.ok.part holds18_35 0 3127 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_33 429 3570) (Block.part data18_34 0 1640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 429 3570 (by decide +kernel)) (Block.ok.part holds18_34 0 1640 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_31 3198 801) (Block.add data18_32 (Block.part data18_33 0 429)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3198 801 (by decide +kernel)) (Block.ok.add holds18_32 (Block.ok.part holds18_33 0 429 (by decide +kernel))))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_30 1837 2162) (Block.part data18_31 0 3198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 1837 2162 (by decide +kernel)) (Block.ok.part holds18_31 0 3198 (by decide +kernel)))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_29 509 3489) (Block.part data18_30 0 1837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 509 3489 (by decide +kernel)) (Block.ok.part holds18_30 0 1837 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_27 3116 883) (Block.add data18_28 (Block.part data18_29 0 509)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3116 883 (by decide +kernel)) (Block.ok.add holds18_28 (Block.ok.part holds18_29 0 509 (by decide +kernel))))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_26 1696 2302) (Block.part data18_27 0 3116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 1696 2302 (by decide +kernel)) (Block.ok.part holds18_27 0 3116 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_25 621 3378) (Block.part data18_26 0 1696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 621 3378 (by decide +kernel)) (Block.ok.part holds18_26 0 1696 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 3564 435) (Block.add data18_24 (Block.part data18_25 0 621)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 3564 435 (by decide +kernel)) (Block.ok.add holds18_24 (Block.ok.part holds18_25 0 621 (by decide +kernel))))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_22 2281 1718) (Block.part data18_23 0 3564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2281 1718 (by decide +kernel)) (Block.ok.part holds18_23 0 3564 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_21 1476 2522) (Block.part data18_22 0 2281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1476 2522 (by decide +kernel)) (Block.ok.part holds18_22 0 2281 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_20 471 3528) (Block.part data18_21 0 1476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 471 3528 (by decide +kernel)) (Block.ok.part holds18_21 0 1476 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 3415 583) (Block.add data18_19 (Block.part data18_20 0 471)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 3415 583 (by decide +kernel)) (Block.ok.add holds18_19 (Block.ok.part holds18_20 0 471 (by decide +kernel))))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 2342 1657) (Block.part data18_18 0 3415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 2342 1657 (by decide +kernel)) (Block.ok.part holds18_18 0 3415 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_16 1129 2869) (Block.part data18_17 0 2342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1129 2869 (by decide +kernel)) (Block.ok.part holds18_17 0 2342 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_15 72 3927) (Block.part data18_16 0 1129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 72 3927 (by decide +kernel)) (Block.ok.part holds18_16 0 1129 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 3117 881) (Block.add data18_14 (Block.part data18_15 0 72)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 3117 881 (by decide +kernel)) (Block.ok.add holds18_14 (Block.ok.part holds18_15 0 72 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 2173 1826) (Block.part data18_13 0 3117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 2173 1826 (by decide +kernel)) (Block.ok.part holds18_13 0 3117 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 997 3002) (Block.part data18_12 0 2173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 997 3002 (by decide +kernel)) (Block.ok.part holds18_12 0 2173 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 63 3935) (Block.part data18_11 0 997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 63 3935 (by decide +kernel)) (Block.ok.part holds18_11 0 997 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 3215 783) (Block.add data18_9 (Block.part data18_10 0 63)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 3215 783 (by decide +kernel)) (Block.ok.add holds18_9 (Block.ok.part holds18_10 0 63 (by decide +kernel))))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 2310 1689) (Block.part data18_8 0 3215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2310 1689 (by decide +kernel)) (Block.ok.part holds18_8 0 3215 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 1474 2525) (Block.part data18_7 0 2310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1474 2525 (by decide +kernel)) (Block.ok.part holds18_7 0 2310 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 402 3596) (Block.part data18_6 0 1474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 402 3596 (by decide +kernel)) (Block.ok.part holds18_6 0 1474 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3333 666) (Block.add data18_4 (Block.part data18_5 0 402)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3333 666 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 402 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2254 1744) (Block.part data18_3 0 3333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2254 1744 (by decide +kernel)) (Block.ok.part holds18_3 0 3333 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1260 2739) (Block.part data18_2 0 2254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1260 2739 (by decide +kernel)) (Block.ok.part holds18_2 0 2254 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1260 (by decide +kernel)))

theorem holds16_58 : Block.ok 16 data16_58 :=
  Block.pass (b := (Block.add (Block.part data17_83 2616 1391) data17_84)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_83 2616 1391 (by decide +kernel)) holds17_84)

theorem holds16_57 : Block.ok 16 data16_57 :=
  Block.pass (b := (Block.add (Block.part data17_82 1105 2902) (Block.part data17_83 0 2616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_82 1105 2902 (by decide +kernel)) (Block.ok.part holds17_83 0 2616 (by decide +kernel)))

theorem holds16_56 : Block.ok 16 data16_56 :=
  Block.pass (b := (Block.add (Block.part data17_80 3588 419) (Block.add data17_81 (Block.part data17_82 0 1105)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_80 3588 419 (by decide +kernel)) (Block.ok.add holds17_81 (Block.ok.part holds17_82 0 1105 (by decide +kernel))))

theorem holds16_55 : Block.ok 16 data16_55 :=
  Block.pass (b := (Block.add (Block.part data17_79 1929 2079) (Block.part data17_80 0 3588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_79 1929 2079 (by decide +kernel)) (Block.ok.part holds17_80 0 3588 (by decide +kernel)))
