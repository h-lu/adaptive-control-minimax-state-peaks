module

public import PeakReview.Proofs.Edge16S024.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,981 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S024
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_17 1161 2804) (Block.part data24_18 0 997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 1161 2804 (by decide +kernel)) (Block.ok.part holds24_18 0 997 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_16 1131 2833) (Block.part data24_17 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 1131 2833 (by decide +kernel)) (Block.ok.part holds24_17 0 1161 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_15 951 3013) (Block.part data24_16 0 1131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 951 3013 (by decide +kernel)) (Block.ok.part holds24_16 0 1131 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_14 883 3081) (Block.part data24_15 0 951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 883 3081 (by decide +kernel)) (Block.ok.part holds24_15 0 951 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_13 899 3065) (Block.part data24_14 0 883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 899 3065 (by decide +kernel)) (Block.ok.part holds24_14 0 883 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_12 805 3160) (Block.part data24_13 0 899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 805 3160 (by decide +kernel)) (Block.ok.part holds24_13 0 899 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_11 710 3254) (Block.part data24_12 0 805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 710 3254 (by decide +kernel)) (Block.ok.part holds24_12 0 805 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_10 673 3291) (Block.part data24_11 0 710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 673 3291 (by decide +kernel)) (Block.ok.part holds24_11 0 710 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_9 648 3316) (Block.part data24_10 0 673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 648 3316 (by decide +kernel)) (Block.ok.part holds24_10 0 673 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_8 859 3106) (Block.part data24_9 0 648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 859 3106 (by decide +kernel)) (Block.ok.part holds24_9 0 648 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 1168 2796) (Block.part data24_8 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 1168 2796 (by decide +kernel)) (Block.ok.part holds24_8 0 859 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_6 1244 2720) (Block.part data24_7 0 1168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 1244 2720 (by decide +kernel)) (Block.ok.part holds24_7 0 1168 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_5 1328 2636) (Block.part data24_6 0 1244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1328 2636 (by decide +kernel)) (Block.ok.part holds24_6 0 1244 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 1356 2609) (Block.part data24_5 0 1328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1356 2609 (by decide +kernel)) (Block.ok.part holds24_5 0 1328 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 1195 2769) (Block.part data24_4 0 1356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1195 2769 (by decide +kernel)) (Block.ok.part holds24_4 0 1356 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 802 3162) (Block.part data24_3 0 1195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 802 3162 (by decide +kernel)) (Block.ok.part holds24_3 0 1195 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 426 3538) (Block.part data24_2 0 802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 426 3538 (by decide +kernel)) (Block.ok.part holds24_2 0 802 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 426 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.part data23_26 739 3254)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_26 739 3254 (by decide +kernel))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_25 1595 2398) (Block.part data23_26 0 739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 1595 2398 (by decide +kernel)) (Block.ok.part holds23_26 0 739 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_24 2366 1627) (Block.part data23_25 0 1595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 2366 1627 (by decide +kernel)) (Block.ok.part holds23_25 0 1595 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_23 3126 867) (Block.part data23_24 0 2366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 3126 867 (by decide +kernel)) (Block.ok.part holds23_24 0 2366 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_22 3748 245) (Block.part data23_23 0 3126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 3748 245 (by decide +kernel)) (Block.ok.part holds23_23 0 3126 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.part data23_22 442 3306)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_22 442 3306 (by decide +kernel))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_21 1145 2848) (Block.part data23_22 0 442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 1145 2848 (by decide +kernel)) (Block.ok.part holds23_22 0 442 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_20 1730 2263) (Block.part data23_21 0 1145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 1730 2263 (by decide +kernel)) (Block.ok.part holds23_21 0 1145 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_19 2400 1593) (Block.part data23_20 0 1730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2400 1593 (by decide +kernel)) (Block.ok.part holds23_20 0 1730 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_18 3021 971) (Block.part data23_19 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 3021 971 (by decide +kernel)) (Block.ok.part holds23_19 0 2400 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_17 3566 427) (Block.part data23_18 0 3021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 3566 427 (by decide +kernel)) (Block.ok.part holds23_18 0 3021 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.part data23_17 94 3472)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_17 94 3472 (by decide +kernel))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_16 571 3422) (Block.part data23_17 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 571 3422 (by decide +kernel)) (Block.ok.part holds23_17 0 94 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_15 1044 2949) (Block.part data23_16 0 571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 1044 2949 (by decide +kernel)) (Block.ok.part holds23_16 0 571 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_14 1456 2537) (Block.part data23_15 0 1044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 1456 2537 (by decide +kernel)) (Block.ok.part holds23_15 0 1044 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_13 1859 2134) (Block.part data23_14 0 1456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 1859 2134 (by decide +kernel)) (Block.ok.part holds23_14 0 1456 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_12 2459 1534) (Block.part data23_13 0 1859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2459 1534 (by decide +kernel)) (Block.ok.part holds23_13 0 1859 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_11 2915 1078) (Block.part data23_12 0 2459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 2915 1078 (by decide +kernel)) (Block.ok.part holds23_12 0 2459 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_10 3321 672) (Block.part data23_11 0 2915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 3321 672 (by decide +kernel)) (Block.ok.part holds23_11 0 2915 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_9 3779 213) (Block.part data23_10 0 3321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 3779 213 (by decide +kernel)) (Block.ok.part holds23_10 0 3321 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.part data23_9 501 3278)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_9 501 3278 (by decide +kernel))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_8 1190 2803) (Block.part data23_9 0 501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1190 2803 (by decide +kernel)) (Block.ok.part holds23_9 0 501 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_7 2032 1961) (Block.part data23_8 0 1190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2032 1961 (by decide +kernel)) (Block.ok.part holds23_8 0 1190 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 2980 1013) (Block.part data23_7 0 2032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2980 1013 (by decide +kernel)) (Block.ok.part holds23_7 0 2032 (by decide +kernel)))
