module

public import PeakReview.Proofs.Edge16S023S000.Part00008
public import PeakReview.Proofs.Edge16S023S001.Part00008
public import PeakReview.Proofs.Edge16S023S002.Part00010
public import PeakReview.Proofs.Edge16S023S003.Part00013
public import PeakReview.Proofs.Edge16S023S004.Part00012
public import PeakReview.Proofs.Edge16S023S005.Part00012
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S023.Data

/-! Terminal root 16. The kernel checks every transition on 168,666 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds23_67 : Block.ok 16 data23_67 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S005.data0_11 3636 158) Edge16S023S005.data0_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S005.holds0_11 3636 158 (by decide +kernel)) Edge16S023S005.holds0_12)

theorem holds23_66 : Block.ok 16 data23_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S005.data0_10 3412 382) (Block.part Edge16S023S005.data0_11 0 3636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S005.holds0_10 3412 382 (by decide +kernel)) (Block.ok.part Edge16S023S005.holds0_11 0 3636 (by decide +kernel)))

theorem holds23_65 : Block.ok 16 data23_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S005.data0_9 3129 665) (Block.part Edge16S023S005.data0_10 0 3412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S005.holds0_9 3129 665 (by decide +kernel)) (Block.ok.part Edge16S023S005.holds0_10 0 3412 (by decide +kernel)))

theorem holds23_64 : Block.ok 16 data23_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S005.data0_8 2685 1109) (Block.part Edge16S023S005.data0_9 0 3129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S005.holds0_8 2685 1109 (by decide +kernel)) (Block.ok.part Edge16S023S005.holds0_9 0 3129 (by decide +kernel)))

theorem holds23_63 : Block.ok 16 data23_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S005.data0_7 2190 1604) (Block.part Edge16S023S005.data0_8 0 2685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S005.holds0_7 2190 1604 (by decide +kernel)) (Block.ok.part Edge16S023S005.holds0_8 0 2685 (by decide +kernel)))

theorem holds23_62 : Block.ok 16 data23_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S005.data0_6 1772 2022) (Block.part Edge16S023S005.data0_7 0 2190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S005.holds0_6 1772 2022 (by decide +kernel)) (Block.ok.part Edge16S023S005.holds0_7 0 2190 (by decide +kernel)))

theorem holds23_61 : Block.ok 16 data23_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S005.data0_5 1532 2262) (Block.part Edge16S023S005.data0_6 0 1772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S005.holds0_5 1532 2262 (by decide +kernel)) (Block.ok.part Edge16S023S005.holds0_6 0 1772 (by decide +kernel)))

theorem holds23_60 : Block.ok 16 data23_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S005.data0_4 1355 2439) (Block.part Edge16S023S005.data0_5 0 1532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S005.holds0_4 1355 2439 (by decide +kernel)) (Block.ok.part Edge16S023S005.holds0_5 0 1532 (by decide +kernel)))

theorem holds23_59 : Block.ok 16 data23_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S005.data0_3 1051 2743) (Block.part Edge16S023S005.data0_4 0 1355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S005.holds0_3 1051 2743 (by decide +kernel)) (Block.ok.part Edge16S023S005.holds0_4 0 1355 (by decide +kernel)))

theorem holds23_58 : Block.ok 16 data23_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S005.data0_2 703 3091) (Block.part Edge16S023S005.data0_3 0 1051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S005.holds0_2 703 3091 (by decide +kernel)) (Block.ok.part Edge16S023S005.holds0_3 0 1051 (by decide +kernel)))

theorem holds23_57 : Block.ok 16 data23_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S005.data0_1 262 3532) (Block.part Edge16S023S005.data0_2 0 703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S005.holds0_1 262 3532 (by decide +kernel)) (Block.ok.part Edge16S023S005.holds0_2 0 703 (by decide +kernel)))

theorem holds23_56 : Block.ok 16 data23_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S004.data0_12 3408 386) (Block.add Edge16S023S005.data0_0 (Block.part Edge16S023S005.data0_1 0 262)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S004.holds0_12 3408 386 (by decide +kernel)) (Block.ok.add Edge16S023S005.holds0_0 (Block.ok.part Edge16S023S005.holds0_1 0 262 (by decide +kernel))))

theorem holds23_55 : Block.ok 16 data23_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S004.data0_11 2787 1007) (Block.part Edge16S023S004.data0_12 0 3408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S004.holds0_11 2787 1007 (by decide +kernel)) (Block.ok.part Edge16S023S004.holds0_12 0 3408 (by decide +kernel)))

theorem holds23_54 : Block.ok 16 data23_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S004.data0_10 2159 1635) (Block.part Edge16S023S004.data0_11 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S004.holds0_10 2159 1635 (by decide +kernel)) (Block.ok.part Edge16S023S004.holds0_11 0 2787 (by decide +kernel)))

theorem holds23_53 : Block.ok 16 data23_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S004.data0_9 1574 2220) (Block.part Edge16S023S004.data0_10 0 2159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S004.holds0_9 1574 2220 (by decide +kernel)) (Block.ok.part Edge16S023S004.holds0_10 0 2159 (by decide +kernel)))

theorem holds23_52 : Block.ok 16 data23_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S004.data0_8 1003 2791) (Block.part Edge16S023S004.data0_9 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S004.holds0_8 1003 2791 (by decide +kernel)) (Block.ok.part Edge16S023S004.holds0_9 0 1574 (by decide +kernel)))

theorem holds23_51 : Block.ok 16 data23_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S004.data0_7 615 3179) (Block.part Edge16S023S004.data0_8 0 1003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S004.holds0_7 615 3179 (by decide +kernel)) (Block.ok.part Edge16S023S004.holds0_8 0 1003 (by decide +kernel)))

theorem holds23_50 : Block.ok 16 data23_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S004.data0_6 170 3624) (Block.part Edge16S023S004.data0_7 0 615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S004.holds0_6 170 3624 (by decide +kernel)) (Block.ok.part Edge16S023S004.holds0_7 0 615 (by decide +kernel)))

theorem holds23_49 : Block.ok 16 data23_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S004.data0_4 3553 241) (Block.add Edge16S023S004.data0_5 (Block.part Edge16S023S004.data0_6 0 170)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S004.holds0_4 3553 241 (by decide +kernel)) (Block.ok.add Edge16S023S004.holds0_5 (Block.ok.part Edge16S023S004.holds0_6 0 170 (by decide +kernel))))

theorem holds23_48 : Block.ok 16 data23_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S004.data0_3 3096 698) (Block.part Edge16S023S004.data0_4 0 3553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S004.holds0_3 3096 698 (by decide +kernel)) (Block.ok.part Edge16S023S004.holds0_4 0 3553 (by decide +kernel)))

theorem holds23_47 : Block.ok 16 data23_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S004.data0_2 2742 1052) (Block.part Edge16S023S004.data0_3 0 3096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S004.holds0_2 2742 1052 (by decide +kernel)) (Block.ok.part Edge16S023S004.holds0_3 0 3096 (by decide +kernel)))

theorem holds23_46 : Block.ok 16 data23_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S004.data0_1 2342 1452) (Block.part Edge16S023S004.data0_2 0 2742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S004.holds0_1 2342 1452 (by decide +kernel)) (Block.ok.part Edge16S023S004.holds0_2 0 2742 (by decide +kernel)))

theorem holds23_45 : Block.ok 16 data23_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S004.data0_0 1905 1889) (Block.part Edge16S023S004.data0_1 0 2342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S004.holds0_0 1905 1889 (by decide +kernel)) (Block.ok.part Edge16S023S004.holds0_1 0 2342 (by decide +kernel)))

theorem holds23_44 : Block.ok 16 data23_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S003.data0_12 1309 2485) (Block.part Edge16S023S004.data0_0 0 1905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S003.holds0_12 1309 2485 (by decide +kernel)) (Block.ok.part Edge16S023S004.holds0_0 0 1905 (by decide +kernel)))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S003.data0_11 737 3057) (Block.part Edge16S023S003.data0_12 0 1309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S003.holds0_11 737 3057 (by decide +kernel)) (Block.ok.part Edge16S023S003.holds0_12 0 1309 (by decide +kernel)))

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S003.data0_10 54 3740) (Block.part Edge16S023S003.data0_11 0 737))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S003.holds0_10 54 3740 (by decide +kernel)) (Block.ok.part Edge16S023S003.holds0_11 0 737 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S003.data0_8 3214 580) (Block.add Edge16S023S003.data0_9 (Block.part Edge16S023S003.data0_10 0 54)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S003.holds0_8 3214 580 (by decide +kernel)) (Block.ok.add Edge16S023S003.holds0_9 (Block.ok.part Edge16S023S003.holds0_10 0 54 (by decide +kernel))))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S003.data0_7 2504 1290) (Block.part Edge16S023S003.data0_8 0 3214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S003.holds0_7 2504 1290 (by decide +kernel)) (Block.ok.part Edge16S023S003.holds0_8 0 3214 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S003.data0_6 1594 2200) (Block.part Edge16S023S003.data0_7 0 2504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S003.holds0_6 1594 2200 (by decide +kernel)) (Block.ok.part Edge16S023S003.holds0_7 0 2504 (by decide +kernel)))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S003.data0_5 792 3002) (Block.part Edge16S023S003.data0_6 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S003.holds0_5 792 3002 (by decide +kernel)) (Block.ok.part Edge16S023S003.holds0_6 0 1594 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S003.data0_3 3767 27) (Block.add Edge16S023S003.data0_4 (Block.part Edge16S023S003.data0_5 0 792)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S003.holds0_3 3767 27 (by decide +kernel)) (Block.ok.add Edge16S023S003.holds0_4 (Block.ok.part Edge16S023S003.holds0_5 0 792 (by decide +kernel))))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S003.data0_2 2958 836) (Block.part Edge16S023S003.data0_3 0 3767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S003.holds0_2 2958 836 (by decide +kernel)) (Block.ok.part Edge16S023S003.holds0_3 0 3767 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S003.data0_1 2009 1785) (Block.part Edge16S023S003.data0_2 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S003.holds0_1 2009 1785 (by decide +kernel)) (Block.ok.part Edge16S023S003.holds0_2 0 2958 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S003.data0_0 1156 2638) (Block.part Edge16S023S003.data0_1 0 2009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S003.holds0_0 1156 2638 (by decide +kernel)) (Block.ok.part Edge16S023S003.holds0_1 0 2009 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S002.data0_12 403 3391) (Block.part Edge16S023S003.data0_0 0 1156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S002.holds0_12 403 3391 (by decide +kernel)) (Block.ok.part Edge16S023S003.holds0_0 0 1156 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S002.data0_10 3451 343) (Block.add Edge16S023S002.data0_11 (Block.part Edge16S023S002.data0_12 0 403)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S002.holds0_10 3451 343 (by decide +kernel)) (Block.ok.add Edge16S023S002.holds0_11 (Block.ok.part Edge16S023S002.holds0_12 0 403 (by decide +kernel))))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S002.data0_9 2525 1269) (Block.part Edge16S023S002.data0_10 0 3451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S002.holds0_9 2525 1269 (by decide +kernel)) (Block.ok.part Edge16S023S002.holds0_10 0 3451 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S002.data0_8 1674 2120) (Block.part Edge16S023S002.data0_9 0 2525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S002.holds0_8 1674 2120 (by decide +kernel)) (Block.ok.part Edge16S023S002.holds0_9 0 2525 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S002.data0_7 955 2839) (Block.part Edge16S023S002.data0_8 0 1674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S002.holds0_7 955 2839 (by decide +kernel)) (Block.ok.part Edge16S023S002.holds0_8 0 1674 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S002.data0_6 186 3608) (Block.part Edge16S023S002.data0_7 0 955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S002.holds0_6 186 3608 (by decide +kernel)) (Block.ok.part Edge16S023S002.holds0_7 0 955 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S002.data0_4 3254 540) (Block.add Edge16S023S002.data0_5 (Block.part Edge16S023S002.data0_6 0 186)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S002.holds0_4 3254 540 (by decide +kernel)) (Block.ok.add Edge16S023S002.holds0_5 (Block.ok.part Edge16S023S002.holds0_6 0 186 (by decide +kernel))))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S002.data0_3 2412 1382) (Block.part Edge16S023S002.data0_4 0 3254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S002.holds0_3 2412 1382 (by decide +kernel)) (Block.ok.part Edge16S023S002.holds0_4 0 3254 (by decide +kernel)))
