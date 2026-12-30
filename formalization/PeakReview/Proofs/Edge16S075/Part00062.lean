module

public import PeakReview.Proofs.Edge16S075.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,498 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_51 965 3049) (Block.part data19_52 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 965 3049 (by decide +kernel)) (Block.ok.part holds19_52 0 1621 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_50 267 3748) (Block.part data19_51 0 965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 267 3748 (by decide +kernel)) (Block.ok.part holds19_51 0 965 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_48 3618 396) (Block.add data19_49 (Block.part data19_50 0 267)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 3618 396 (by decide +kernel)) (Block.ok.add holds19_49 (Block.ok.part holds19_50 0 267 (by decide +kernel))))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_47 3085 929) (Block.part data19_48 0 3618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 3085 929 (by decide +kernel)) (Block.ok.part holds19_48 0 3618 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_46 2449 1565) (Block.part data19_47 0 3085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 2449 1565 (by decide +kernel)) (Block.ok.part holds19_47 0 3085 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_45 1726 2288) (Block.part data19_46 0 2449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 1726 2288 (by decide +kernel)) (Block.ok.part holds19_46 0 2449 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_44 998 3016) (Block.part data19_45 0 1726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 998 3016 (by decide +kernel)) (Block.ok.part holds19_45 0 1726 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_43 273 3741) (Block.part data19_44 0 998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 273 3741 (by decide +kernel)) (Block.ok.part holds19_44 0 998 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_41 3760 254) (Block.add data19_42 (Block.part data19_43 0 273)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 3760 254 (by decide +kernel)) (Block.ok.add holds19_42 (Block.ok.part holds19_43 0 273 (by decide +kernel))))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_40 3079 935) (Block.part data19_41 0 3760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 3079 935 (by decide +kernel)) (Block.ok.part holds19_41 0 3760 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_39 2488 1526) (Block.part data19_40 0 3079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 2488 1526 (by decide +kernel)) (Block.ok.part holds19_40 0 3079 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_38 1945 2069) (Block.part data19_39 0 2488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 1945 2069 (by decide +kernel)) (Block.ok.part holds19_39 0 2488 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_37 1393 2621) (Block.part data19_38 0 1945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 1393 2621 (by decide +kernel)) (Block.ok.part holds19_38 0 1945 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_36 935 3079) (Block.part data19_37 0 1393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 935 3079 (by decide +kernel)) (Block.ok.part holds19_37 0 1393 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_35 451 3563) (Block.part data19_36 0 935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 451 3563 (by decide +kernel)) (Block.ok.part holds19_36 0 935 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_34 1 4013) (Block.part data19_35 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 1 4013 (by decide +kernel)) (Block.ok.part holds19_35 0 451 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_32 3535 479) (Block.add data19_33 (Block.part data19_34 0 1)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 3535 479 (by decide +kernel)) (Block.ok.add holds19_33 (Block.ok.part holds19_34 0 1 (by decide +kernel))))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_31 3050 964) (Block.part data19_32 0 3535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3050 964 (by decide +kernel)) (Block.ok.part holds19_32 0 3535 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_30 2555 1459) (Block.part data19_31 0 3050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 2555 1459 (by decide +kernel)) (Block.ok.part holds19_31 0 3050 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_29 2052 1962) (Block.part data19_30 0 2555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2052 1962 (by decide +kernel)) (Block.ok.part holds19_30 0 2555 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_28 1602 2412) (Block.part data19_29 0 2052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1602 2412 (by decide +kernel)) (Block.ok.part holds19_29 0 2052 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_27 1090 2924) (Block.part data19_28 0 1602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1090 2924 (by decide +kernel)) (Block.ok.part holds19_28 0 1602 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_26 750 3264) (Block.part data19_27 0 1090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 750 3264 (by decide +kernel)) (Block.ok.part holds19_27 0 1090 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_25 378 3636) (Block.part data19_26 0 750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 378 3636 (by decide +kernel)) (Block.ok.part holds19_26 0 750 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_23 3937 77) (Block.add data19_24 (Block.part data19_25 0 378)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3937 77 (by decide +kernel)) (Block.ok.add holds19_24 (Block.ok.part holds19_25 0 378 (by decide +kernel))))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_22 3423 591) (Block.part data19_23 0 3937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3423 591 (by decide +kernel)) (Block.ok.part holds19_23 0 3937 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_21 2963 1051) (Block.part data19_22 0 3423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2963 1051 (by decide +kernel)) (Block.ok.part holds19_22 0 3423 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_20 2414 1600) (Block.part data19_21 0 2963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2414 1600 (by decide +kernel)) (Block.ok.part holds19_21 0 2963 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_19 2066 1948) (Block.part data19_20 0 2414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2066 1948 (by decide +kernel)) (Block.ok.part holds19_20 0 2414 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_18 1756 2258) (Block.part data19_19 0 2066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1756 2258 (by decide +kernel)) (Block.ok.part holds19_19 0 2066 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_17 1362 2652) (Block.part data19_18 0 1756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 1362 2652 (by decide +kernel)) (Block.ok.part holds19_18 0 1756 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_16 1144 2871) (Block.part data19_17 0 1362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1144 2871 (by decide +kernel)) (Block.ok.part holds19_17 0 1362 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_15 889 3125) (Block.part data19_16 0 1144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 889 3125 (by decide +kernel)) (Block.ok.part holds19_16 0 1144 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_14 691 3323) (Block.part data19_15 0 889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 691 3323 (by decide +kernel)) (Block.ok.part holds19_15 0 889 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 415 3599) (Block.part data19_14 0 691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 415 3599 (by decide +kernel)) (Block.ok.part holds19_14 0 691 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 203 3811) (Block.part data19_13 0 415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 203 3811 (by decide +kernel)) (Block.ok.part holds19_13 0 415 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 3911 103) (Block.add data19_11 (Block.part data19_12 0 203)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 3911 103 (by decide +kernel)) (Block.ok.add holds19_11 (Block.ok.part holds19_12 0 203 (by decide +kernel))))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 3601 413) (Block.part data19_10 0 3911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 3601 413 (by decide +kernel)) (Block.ok.part holds19_10 0 3911 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 3187 827) (Block.part data19_9 0 3601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 3187 827 (by decide +kernel)) (Block.ok.part holds19_9 0 3601 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 2872 1142) (Block.part data19_8 0 3187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 2872 1142 (by decide +kernel)) (Block.ok.part holds19_8 0 3187 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 2410 1604) (Block.part data19_7 0 2872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 2410 1604 (by decide +kernel)) (Block.ok.part holds19_7 0 2872 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 2085 1929) (Block.part data19_6 0 2410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2085 1929 (by decide +kernel)) (Block.ok.part holds19_6 0 2410 (by decide +kernel)))
