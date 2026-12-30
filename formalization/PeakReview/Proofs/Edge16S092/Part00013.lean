module

public import PeakReview.Proofs.Edge16S092.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,646 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.part Edge16S092S000.data0_2 432 3190)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S092S000.holds0_2 432 3190 (by decide +kernel))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S000.data0_1 1479 2439) (Block.part Edge16S092S000.data0_2 0 432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S000.holds0_1 1479 2439 (by decide +kernel)) (Block.ok.part Edge16S092S000.holds0_2 0 432 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S092S000.data0_0 2483 1435) (Block.part Edge16S092S000.data0_1 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S092S000.holds0_0 2483 1435 (by decide +kernel)) (Block.ok.part Edge16S092S000.holds0_1 0 1479 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part Edge16S092S000.data0_0 0 2483)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S092S000.holds0_0 0 2483 (by decide +kernel))

theorem holds24_47 : Block.ok 16 data24_47 :=
  Block.pass (b := (Block.add (Block.part data25_44 3893 109) data25_45)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_44 3893 109 (by decide +kernel)) holds25_45)

theorem holds24_46 : Block.ok 16 data24_46 :=
  Block.pass (b := (Block.add (Block.part data25_43 3736 265) (Block.part data25_44 0 3893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_43 3736 265 (by decide +kernel)) (Block.ok.part holds25_44 0 3893 (by decide +kernel)))

theorem holds24_45 : Block.ok 16 data24_45 :=
  Block.pass (b := (Block.add (Block.part data25_42 3644 358) (Block.part data25_43 0 3736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_42 3644 358 (by decide +kernel)) (Block.ok.part holds25_43 0 3736 (by decide +kernel)))

theorem holds24_44 : Block.ok 16 data24_44 :=
  Block.pass (b := (Block.add (Block.part data25_41 3704 298) (Block.part data25_42 0 3644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_41 3704 298 (by decide +kernel)) (Block.ok.part holds25_42 0 3644 (by decide +kernel)))

theorem holds24_43 : Block.ok 16 data24_43 :=
  Block.pass (b := (Block.add (Block.part data25_40 3657 344) (Block.part data25_41 0 3704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_40 3657 344 (by decide +kernel)) (Block.ok.part holds25_41 0 3704 (by decide +kernel)))

theorem holds24_42 : Block.ok 16 data24_42 :=
  Block.pass (b := (Block.add (Block.part data25_39 3528 474) (Block.part data25_40 0 3657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_39 3528 474 (by decide +kernel)) (Block.ok.part holds25_40 0 3657 (by decide +kernel)))

theorem holds24_41 : Block.ok 16 data24_41 :=
  Block.pass (b := (Block.add (Block.part data25_38 3211 791) (Block.part data25_39 0 3528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_38 3211 791 (by decide +kernel)) (Block.ok.part holds25_39 0 3528 (by decide +kernel)))

theorem holds24_40 : Block.ok 16 data24_40 :=
  Block.pass (b := (Block.add (Block.part data25_37 2936 1065) (Block.part data25_38 0 3211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_37 2936 1065 (by decide +kernel)) (Block.ok.part holds25_38 0 3211 (by decide +kernel)))

theorem holds24_39 : Block.ok 16 data24_39 :=
  Block.pass (b := (Block.add (Block.part data25_36 2744 1258) (Block.part data25_37 0 2936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_36 2744 1258 (by decide +kernel)) (Block.ok.part holds25_37 0 2936 (by decide +kernel)))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part data25_35 2664 1338) (Block.part data25_36 0 2744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_35 2664 1338 (by decide +kernel)) (Block.ok.part holds25_36 0 2744 (by decide +kernel)))

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part data25_34 2675 1326) (Block.part data25_35 0 2664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_34 2675 1326 (by decide +kernel)) (Block.ok.part holds25_35 0 2664 (by decide +kernel)))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part data25_33 2828 1174) (Block.part data25_34 0 2675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_33 2828 1174 (by decide +kernel)) (Block.ok.part holds25_34 0 2675 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part data25_32 3170 832) (Block.part data25_33 0 2828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 3170 832 (by decide +kernel)) (Block.ok.part holds25_33 0 2828 (by decide +kernel)))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part data25_31 3500 501) (Block.part data25_32 0 3170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 3500 501 (by decide +kernel)) (Block.ok.part holds25_32 0 3170 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part data25_30 3655 347) (Block.part data25_31 0 3500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_30 3655 347 (by decide +kernel)) (Block.ok.part holds25_31 0 3500 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part data25_29 3771 231) (Block.part data25_30 0 3655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 3771 231 (by decide +kernel)) (Block.ok.part holds25_30 0 3655 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part data25_28 3980 21) (Block.part data25_29 0 3771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 3980 21 (by decide +kernel)) (Block.ok.part holds25_29 0 3771 (by decide +kernel)))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.part data25_28 226 3754)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_28 226 3754 (by decide +kernel))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_27 444 3558) (Block.part data25_28 0 226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 444 3558 (by decide +kernel)) (Block.ok.part holds25_28 0 226 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_26 480 3522) (Block.part data25_27 0 444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 480 3522 (by decide +kernel)) (Block.ok.part holds25_27 0 444 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_25 645 3356) (Block.part data25_26 0 480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 645 3356 (by decide +kernel)) (Block.ok.part holds25_26 0 480 (by decide +kernel)))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_24 593 3409) (Block.part data25_25 0 645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_24 593 3409 (by decide +kernel)) (Block.ok.part holds25_25 0 645 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_23 486 3515) (Block.part data25_24 0 593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 486 3515 (by decide +kernel)) (Block.ok.part holds25_24 0 593 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_22 289 3713) (Block.part data25_23 0 486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 289 3713 (by decide +kernel)) (Block.ok.part holds25_23 0 486 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_21 13 3989) (Block.part data25_22 0 289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 13 3989 (by decide +kernel)) (Block.ok.part holds25_22 0 289 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_19 3767 235) (Block.add data25_20 (Block.part data25_21 0 13)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 3767 235 (by decide +kernel)) (Block.ok.add holds25_20 (Block.ok.part holds25_21 0 13 (by decide +kernel))))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_18 3551 451) (Block.part data25_19 0 3767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 3551 451 (by decide +kernel)) (Block.ok.part holds25_19 0 3767 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_17 3337 664) (Block.part data25_18 0 3551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 3337 664 (by decide +kernel)) (Block.ok.part holds25_18 0 3551 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_16 3081 921) (Block.part data25_17 0 3337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 3081 921 (by decide +kernel)) (Block.ok.part holds25_17 0 3337 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_15 3070 932) (Block.part data25_16 0 3081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 3070 932 (by decide +kernel)) (Block.ok.part holds25_16 0 3081 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_14 3142 859) (Block.part data25_15 0 3070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 3142 859 (by decide +kernel)) (Block.ok.part holds25_15 0 3070 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_13 3383 619) (Block.part data25_14 0 3142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 3383 619 (by decide +kernel)) (Block.ok.part holds25_14 0 3142 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_12 3708 294) (Block.part data25_13 0 3383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 3708 294 (by decide +kernel)) (Block.ok.part holds25_13 0 3383 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.part data25_12 56 3652)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_12 56 3652 (by decide +kernel))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_11 342 3659) (Block.part data25_12 0 56))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 342 3659 (by decide +kernel)) (Block.ok.part holds25_12 0 56 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_10 864 3138) (Block.part data25_11 0 342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 864 3138 (by decide +kernel)) (Block.ok.part holds25_11 0 342 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_9 1593 2409) (Block.part data25_10 0 864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 1593 2409 (by decide +kernel)) (Block.ok.part holds25_10 0 864 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_8 2217 1784) (Block.part data25_9 0 1593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 2217 1784 (by decide +kernel)) (Block.ok.part holds25_9 0 1593 (by decide +kernel)))
