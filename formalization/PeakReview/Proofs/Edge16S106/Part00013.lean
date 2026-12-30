module

public import PeakReview.Proofs.Edge16S106.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,987 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_40 : Block.ok 16 data25_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S003.data0_5 3523 307) (Block.add Edge16S106S003.data0_6 (Block.part Edge16S106S003.data0_7 0 720)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S003.holds0_5 3523 307 (by decide +kernel)) (Block.ok.add Edge16S106S003.holds0_6 (Block.ok.part Edge16S106S003.holds0_7 0 720 (by decide +kernel))))

theorem holds25_39 : Block.ok 16 data25_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S003.data0_4 2362 1467) (Block.part Edge16S106S003.data0_5 0 3523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S003.holds0_4 2362 1467 (by decide +kernel)) (Block.ok.part Edge16S106S003.holds0_5 0 3523 (by decide +kernel)))

theorem holds25_38 : Block.ok 16 data25_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S003.data0_3 1071 2758) (Block.part Edge16S106S003.data0_4 0 2362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S003.holds0_3 1071 2758 (by decide +kernel)) (Block.ok.part Edge16S106S003.holds0_4 0 2362 (by decide +kernel)))

theorem holds25_37 : Block.ok 16 data25_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S003.data0_1 3712 117) (Block.add Edge16S106S003.data0_2 (Block.part Edge16S106S003.data0_3 0 1071)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S003.holds0_1 3712 117 (by decide +kernel)) (Block.ok.add Edge16S106S003.holds0_2 (Block.ok.part Edge16S106S003.holds0_3 0 1071 (by decide +kernel))))

theorem holds25_36 : Block.ok 16 data25_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S003.data0_0 2860 969) (Block.part Edge16S106S003.data0_1 0 3712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S003.holds0_0 2860 969 (by decide +kernel)) (Block.ok.part Edge16S106S003.holds0_1 0 3712 (by decide +kernel)))

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S002.data0_12 2001 1829) (Block.part Edge16S106S003.data0_0 0 2860))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S002.holds0_12 2001 1829 (by decide +kernel)) (Block.ok.part Edge16S106S003.holds0_0 0 2860 (by decide +kernel)))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S002.data0_11 1207 2622) (Block.part Edge16S106S002.data0_12 0 2001))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S002.holds0_11 1207 2622 (by decide +kernel)) (Block.ok.part Edge16S106S002.holds0_12 0 2001 (by decide +kernel)))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S002.data0_10 438 3391) (Block.part Edge16S106S002.data0_11 0 1207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S002.holds0_10 438 3391 (by decide +kernel)) (Block.ok.part Edge16S106S002.holds0_11 0 1207 (by decide +kernel)))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S002.data0_8 3538 291) (Block.add Edge16S106S002.data0_9 (Block.part Edge16S106S002.data0_10 0 438)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S002.holds0_8 3538 291 (by decide +kernel)) (Block.ok.add Edge16S106S002.holds0_9 (Block.ok.part Edge16S106S002.holds0_10 0 438 (by decide +kernel))))

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S002.data0_7 2762 1067) (Block.part Edge16S106S002.data0_8 0 3538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S002.holds0_7 2762 1067 (by decide +kernel)) (Block.ok.part Edge16S106S002.holds0_8 0 3538 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S002.data0_6 1891 1939) (Block.part Edge16S106S002.data0_7 0 2762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S002.holds0_6 1891 1939 (by decide +kernel)) (Block.ok.part Edge16S106S002.holds0_7 0 2762 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S002.data0_5 971 2858) (Block.part Edge16S106S002.data0_6 0 1891))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S002.holds0_5 971 2858 (by decide +kernel)) (Block.ok.part Edge16S106S002.holds0_6 0 1891 (by decide +kernel)))

theorem holds25_28 : Block.ok 16 data25_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S002.data0_3 3827 3) (Block.add Edge16S106S002.data0_4 (Block.part Edge16S106S002.data0_5 0 971)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S002.holds0_3 3827 3 (by decide +kernel)) (Block.ok.add Edge16S106S002.holds0_4 (Block.ok.part Edge16S106S002.holds0_5 0 971 (by decide +kernel))))

theorem holds25_27 : Block.ok 16 data25_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S002.data0_2 2776 1053) (Block.part Edge16S106S002.data0_3 0 3827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S002.holds0_2 2776 1053 (by decide +kernel)) (Block.ok.part Edge16S106S002.holds0_3 0 3827 (by decide +kernel)))

theorem holds25_26 : Block.ok 16 data25_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S002.data0_1 1635 2194) (Block.part Edge16S106S002.data0_2 0 2776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S002.holds0_1 1635 2194 (by decide +kernel)) (Block.ok.part Edge16S106S002.holds0_2 0 2776 (by decide +kernel)))

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S002.data0_0 644 3185) (Block.part Edge16S106S002.data0_1 0 1635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S002.holds0_0 644 3185 (by decide +kernel)) (Block.ok.part Edge16S106S002.holds0_1 0 1635 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S001.data0_11 3442 387) (Block.add Edge16S106S001.data0_12 (Block.part Edge16S106S002.data0_0 0 644)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S001.holds0_11 3442 387 (by decide +kernel)) (Block.ok.add Edge16S106S001.holds0_12 (Block.ok.part Edge16S106S002.holds0_0 0 644 (by decide +kernel))))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S001.data0_10 2508 1321) (Block.part Edge16S106S001.data0_11 0 3442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S001.holds0_10 2508 1321 (by decide +kernel)) (Block.ok.part Edge16S106S001.holds0_11 0 3442 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S001.data0_9 1696 2134) (Block.part Edge16S106S001.data0_10 0 2508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S001.holds0_9 1696 2134 (by decide +kernel)) (Block.ok.part Edge16S106S001.holds0_10 0 2508 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S001.data0_8 827 3002) (Block.part Edge16S106S001.data0_9 0 1696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S001.holds0_8 827 3002 (by decide +kernel)) (Block.ok.part Edge16S106S001.holds0_9 0 1696 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S001.data0_6 3801 29) (Block.add Edge16S106S001.data0_7 (Block.part Edge16S106S001.data0_8 0 827)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S001.holds0_6 3801 29 (by decide +kernel)) (Block.ok.add Edge16S106S001.holds0_7 (Block.ok.part Edge16S106S001.holds0_8 0 827 (by decide +kernel))))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S001.data0_5 3062 767) (Block.part Edge16S106S001.data0_6 0 3801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S001.holds0_5 3062 767 (by decide +kernel)) (Block.ok.part Edge16S106S001.holds0_6 0 3801 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S001.data0_4 2448 1381) (Block.part Edge16S106S001.data0_5 0 3062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S001.holds0_4 2448 1381 (by decide +kernel)) (Block.ok.part Edge16S106S001.holds0_5 0 3062 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S001.data0_3 1863 1967) (Block.part Edge16S106S001.data0_4 0 2448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S001.holds0_3 1863 1967 (by decide +kernel)) (Block.ok.part Edge16S106S001.holds0_4 0 2448 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S001.data0_2 1401 2428) (Block.part Edge16S106S001.data0_3 0 1863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S001.holds0_2 1401 2428 (by decide +kernel)) (Block.ok.part Edge16S106S001.holds0_3 0 1863 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S001.data0_1 1204 2625) (Block.part Edge16S106S001.data0_2 0 1401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S001.holds0_1 1204 2625 (by decide +kernel)) (Block.ok.part Edge16S106S001.holds0_2 0 1401 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S001.data0_0 972 2857) (Block.part Edge16S106S001.data0_1 0 1204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S001.holds0_0 972 2857 (by decide +kernel)) (Block.ok.part Edge16S106S001.holds0_1 0 1204 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_12 859 2971) (Block.part Edge16S106S001.data0_0 0 972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_12 859 2971 (by decide +kernel)) (Block.ok.part Edge16S106S001.holds0_0 0 972 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_11 903 2926) (Block.part Edge16S106S000.data0_12 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_11 903 2926 (by decide +kernel)) (Block.ok.part Edge16S106S000.holds0_12 0 859 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_10 884 2945) (Block.part Edge16S106S000.data0_11 0 903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_10 884 2945 (by decide +kernel)) (Block.ok.part Edge16S106S000.holds0_11 0 903 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_9 744 3086) (Block.part Edge16S106S000.data0_10 0 884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_9 744 3086 (by decide +kernel)) (Block.ok.part Edge16S106S000.holds0_10 0 884 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_8 588 3241) (Block.part Edge16S106S000.data0_9 0 744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_8 588 3241 (by decide +kernel)) (Block.ok.part Edge16S106S000.holds0_9 0 744 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_7 385 3444) (Block.part Edge16S106S000.data0_8 0 588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_7 385 3444 (by decide +kernel)) (Block.ok.part Edge16S106S000.holds0_8 0 588 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_6 497 3333) (Block.part Edge16S106S000.data0_7 0 385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_6 497 3333 (by decide +kernel)) (Block.ok.part Edge16S106S000.holds0_7 0 385 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_5 866 2963) (Block.part Edge16S106S000.data0_6 0 497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_5 866 2963 (by decide +kernel)) (Block.ok.part Edge16S106S000.holds0_6 0 497 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_4 1480 2349) (Block.part Edge16S106S000.data0_5 0 866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_4 1480 2349 (by decide +kernel)) (Block.ok.part Edge16S106S000.holds0_5 0 866 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_3 1969 1861) (Block.part Edge16S106S000.data0_4 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_3 1969 1861 (by decide +kernel)) (Block.ok.part Edge16S106S000.holds0_4 0 1480 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_2 2483 1346) (Block.part Edge16S106S000.data0_3 0 1969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_2 2483 1346 (by decide +kernel)) (Block.ok.part Edge16S106S000.holds0_3 0 1969 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_1 2926 903) (Block.part Edge16S106S000.data0_2 0 2483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_1 2926 903 (by decide +kernel)) (Block.ok.part Edge16S106S000.holds0_2 0 2483 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S106S000.data0_0 3480 349) (Block.part Edge16S106S000.data0_1 0 2926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S106S000.holds0_0 3480 349 (by decide +kernel)) (Block.ok.part Edge16S106S000.holds0_1 0 2926 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part Edge16S106S000.data0_0 0 3480)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S106S000.holds0_0 0 3480 (by decide +kernel))

theorem holds24_67 : Block.ok 16 data24_67 :=
  Block.pass (b := (Block.add (Block.part data25_81 3112 912) data25_82)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_81 3112 912 (by decide +kernel)) holds25_82)
