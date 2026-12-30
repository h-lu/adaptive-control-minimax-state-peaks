module

public import PeakReview.Proofs.Edge16S026.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,282 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_31 460 3520) (Block.part data24_32 0 936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 460 3520 (by decide +kernel)) (Block.ok.part holds24_32 0 936 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_30 38 3942) (Block.part data24_31 0 460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 38 3942 (by decide +kernel)) (Block.ok.part holds24_31 0 460 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_28 3601 379) (Block.add data24_29 (Block.part data24_30 0 38)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 3601 379 (by decide +kernel)) (Block.ok.add holds24_29 (Block.ok.part holds24_30 0 38 (by decide +kernel))))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_27 3244 736) (Block.part data24_28 0 3601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 3244 736 (by decide +kernel)) (Block.ok.part holds24_28 0 3601 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_26 2943 1037) (Block.part data24_27 0 3244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 2943 1037 (by decide +kernel)) (Block.ok.part holds24_27 0 3244 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_25 2603 1377) (Block.part data24_26 0 2943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 2603 1377 (by decide +kernel)) (Block.ok.part holds24_26 0 2943 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_24 2275 1705) (Block.part data24_25 0 2603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 2275 1705 (by decide +kernel)) (Block.ok.part holds24_25 0 2603 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_23 1934 2046) (Block.part data24_24 0 2275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 1934 2046 (by decide +kernel)) (Block.ok.part holds24_24 0 2275 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_22 1465 2515) (Block.part data24_23 0 1934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 1465 2515 (by decide +kernel)) (Block.ok.part holds24_23 0 1934 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_21 1017 2963) (Block.part data24_22 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 1017 2963 (by decide +kernel)) (Block.ok.part holds24_22 0 1465 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_20 401 3579) (Block.part data24_21 0 1017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 401 3579 (by decide +kernel)) (Block.ok.part holds24_21 0 1017 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_18 3840 140) (Block.add data24_19 (Block.part data24_20 0 401)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 3840 140 (by decide +kernel)) (Block.ok.add holds24_19 (Block.ok.part holds24_20 0 401 (by decide +kernel))))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_17 3283 697) (Block.part data24_18 0 3840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 3283 697 (by decide +kernel)) (Block.ok.part holds24_18 0 3840 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_16 2871 1109) (Block.part data24_17 0 3283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 2871 1109 (by decide +kernel)) (Block.ok.part holds24_17 0 3283 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_15 2426 1554) (Block.part data24_16 0 2871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 2426 1554 (by decide +kernel)) (Block.ok.part holds24_16 0 2871 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_14 1816 2164) (Block.part data24_15 0 2426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 1816 2164 (by decide +kernel)) (Block.ok.part holds24_15 0 2426 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_13 1549 2431) (Block.part data24_14 0 1816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 1549 2431 (by decide +kernel)) (Block.ok.part holds24_14 0 1816 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_12 1020 2960) (Block.part data24_13 0 1549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 1020 2960 (by decide +kernel)) (Block.ok.part holds24_13 0 1549 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_11 397 3583) (Block.part data24_12 0 1020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 397 3583 (by decide +kernel)) (Block.ok.part holds24_12 0 1020 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_9 3722 259) (Block.add data24_10 (Block.part data24_11 0 397)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 3722 259 (by decide +kernel)) (Block.ok.add holds24_10 (Block.ok.part holds24_11 0 397 (by decide +kernel))))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_8 3171 809) (Block.part data24_9 0 3722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3171 809 (by decide +kernel)) (Block.ok.part holds24_9 0 3722 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_7 3031 949) (Block.part data24_8 0 3171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 3031 949 (by decide +kernel)) (Block.ok.part holds24_8 0 3171 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_6 2937 1043) (Block.part data24_7 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 2937 1043 (by decide +kernel)) (Block.ok.part holds24_7 0 3031 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_5 2946 1034) (Block.part data24_6 0 2937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 2946 1034 (by decide +kernel)) (Block.ok.part holds24_6 0 2937 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_4 3013 967) (Block.part data24_5 0 2946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 3013 967 (by decide +kernel)) (Block.ok.part holds24_5 0 2946 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_3 3040 940) (Block.part data24_4 0 3013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 3040 940 (by decide +kernel)) (Block.ok.part holds24_4 0 3013 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_2 3128 852) (Block.part data24_3 0 3040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 3128 852 (by decide +kernel)) (Block.ok.part holds24_3 0 3040 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 3268 712) (Block.part data24_2 0 3128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 3268 712 (by decide +kernel)) (Block.ok.part holds24_2 0 3128 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 3553 427) (Block.part data24_1 0 3268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 3553 427 (by decide +kernel)) (Block.ok.part holds24_1 0 3268 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 3553)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 3553 (by decide +kernel))

theorem holds22_58 : Block.ok 16 data22_58 :=
  Block.pass (b := (Block.part data23_54 776 3241)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_54 776 3241 (by decide +kernel))

theorem holds22_57 : Block.ok 16 data22_57 :=
  Block.pass (b := (Block.add (Block.part data23_53 1376 2641) (Block.part data23_54 0 776))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_53 1376 2641 (by decide +kernel)) (Block.ok.part holds23_54 0 776 (by decide +kernel)))

theorem holds22_56 : Block.ok 16 data22_56 :=
  Block.pass (b := (Block.add (Block.part data23_52 1957 2060) (Block.part data23_53 0 1376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_52 1957 2060 (by decide +kernel)) (Block.ok.part holds23_53 0 1376 (by decide +kernel)))

theorem holds22_55 : Block.ok 16 data22_55 :=
  Block.pass (b := (Block.add (Block.part data23_51 2250 1767) (Block.part data23_52 0 1957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_51 2250 1767 (by decide +kernel)) (Block.ok.part holds23_52 0 1957 (by decide +kernel)))

theorem holds22_54 : Block.ok 16 data22_54 :=
  Block.pass (b := (Block.add (Block.part data23_50 2540 1477) (Block.part data23_51 0 2250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_50 2540 1477 (by decide +kernel)) (Block.ok.part holds23_51 0 2250 (by decide +kernel)))

theorem holds22_53 : Block.ok 16 data22_53 :=
  Block.pass (b := (Block.add (Block.part data23_49 2907 1110) (Block.part data23_50 0 2540))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_49 2907 1110 (by decide +kernel)) (Block.ok.part holds23_50 0 2540 (by decide +kernel)))

theorem holds22_52 : Block.ok 16 data22_52 :=
  Block.pass (b := (Block.add (Block.part data23_48 3290 727) (Block.part data23_49 0 2907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_48 3290 727 (by decide +kernel)) (Block.ok.part holds23_49 0 2907 (by decide +kernel)))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part data23_47 3554 463) (Block.part data23_48 0 3290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_47 3554 463 (by decide +kernel)) (Block.ok.part holds23_48 0 3290 (by decide +kernel)))

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part data23_46 3888 129) (Block.part data23_47 0 3554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_46 3888 129 (by decide +kernel)) (Block.ok.part holds23_47 0 3554 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.part data23_46 307 3581)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_46 307 3581 (by decide +kernel))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part data23_45 619 3398) (Block.part data23_46 0 307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_45 619 3398 (by decide +kernel)) (Block.ok.part holds23_46 0 307 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part data23_44 895 3121) (Block.part data23_45 0 619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_44 895 3121 (by decide +kernel)) (Block.ok.part holds23_45 0 619 (by decide +kernel)))
