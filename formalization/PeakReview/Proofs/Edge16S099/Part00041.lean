module

public import PeakReview.Proofs.Edge16S099.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,029 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_17 123 3829) (Block.part data25_18 0 571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 123 3829 (by decide +kernel)) (Block.ok.part holds25_18 0 571 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_15 3866 86) (Block.add data25_16 (Block.part data25_17 0 123)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 3866 86 (by decide +kernel)) (Block.ok.add holds25_16 (Block.ok.part holds25_17 0 123 (by decide +kernel))))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_14 3686 265) (Block.part data25_15 0 3866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 3686 265 (by decide +kernel)) (Block.ok.part holds25_15 0 3866 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_13 3578 374) (Block.part data25_14 0 3686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 3578 374 (by decide +kernel)) (Block.ok.part holds25_14 0 3686 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_12 3118 834) (Block.part data25_13 0 3578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 3118 834 (by decide +kernel)) (Block.ok.part holds25_13 0 3578 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_11 2557 1394) (Block.part data25_12 0 3118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 2557 1394 (by decide +kernel)) (Block.ok.part holds25_12 0 3118 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_10 1655 2297) (Block.part data25_11 0 2557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 1655 2297 (by decide +kernel)) (Block.ok.part holds25_11 0 2557 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_9 729 3223) (Block.part data25_10 0 1655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 729 3223 (by decide +kernel)) (Block.ok.part holds25_10 0 1655 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_8 156 3795) (Block.part data25_9 0 729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 156 3795 (by decide +kernel)) (Block.ok.part holds25_9 0 729 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_6 3684 268) (Block.add data25_7 (Block.part data25_8 0 156)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 3684 268 (by decide +kernel)) (Block.ok.add holds25_7 (Block.ok.part holds25_8 0 156 (by decide +kernel))))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_5 3275 676) (Block.part data25_6 0 3684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 3275 676 (by decide +kernel)) (Block.ok.part holds25_6 0 3684 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_4 2897 1055) (Block.part data25_5 0 3275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 2897 1055 (by decide +kernel)) (Block.ok.part holds25_5 0 3275 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 2799 1153) (Block.part data25_4 0 2897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2799 1153 (by decide +kernel)) (Block.ok.part holds25_4 0 2897 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 2743 1208) (Block.part data25_3 0 2799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2743 1208 (by decide +kernel)) (Block.ok.part holds25_3 0 2799 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2813 1139) (Block.part data25_2 0 2743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2813 1139 (by decide +kernel)) (Block.ok.part holds25_2 0 2743 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 3122 829) (Block.part data25_1 0 2813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3122 829 (by decide +kernel)) (Block.ok.part holds25_1 0 2813 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 3122)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 3122 (by decide +kernel))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_37 2832 1133) data24_38)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 2832 1133 (by decide +kernel)) holds24_38)

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_36 1675 2290) (Block.part data24_37 0 2832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 1675 2290 (by decide +kernel)) (Block.ok.part holds24_37 0 2832 (by decide +kernel)))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_35 463 3502) (Block.part data24_36 0 1675))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 463 3502 (by decide +kernel)) (Block.ok.part holds24_36 0 1675 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_33 3128 838) (Block.add data24_34 (Block.part data24_35 0 463)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_33 3128 838 (by decide +kernel)) (Block.ok.add holds24_34 (Block.ok.part holds24_35 0 463 (by decide +kernel))))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_32 1991 1974) (Block.part data24_33 0 3128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 1991 1974 (by decide +kernel)) (Block.ok.part holds24_33 0 3128 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_31 792 3173) (Block.part data24_32 0 1991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 792 3173 (by decide +kernel)) (Block.ok.part holds24_32 0 1991 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_29 3625 340) (Block.add data24_30 (Block.part data24_31 0 792)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 3625 340 (by decide +kernel)) (Block.ok.add holds24_30 (Block.ok.part holds24_31 0 792 (by decide +kernel))))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_28 2402 1563) (Block.part data24_29 0 3625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 2402 1563 (by decide +kernel)) (Block.ok.part holds24_29 0 3625 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_27 1100 2866) (Block.part data24_28 0 2402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 1100 2866 (by decide +kernel)) (Block.ok.part holds24_28 0 2402 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_26 70 3895) (Block.part data24_27 0 1100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 70 3895 (by decide +kernel)) (Block.ok.part holds24_27 0 1100 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_24 2961 1004) (Block.add data24_25 (Block.part data24_26 0 70)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 2961 1004 (by decide +kernel)) (Block.ok.add holds24_25 (Block.ok.part holds24_26 0 70 (by decide +kernel))))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_23 1859 2106) (Block.part data24_24 0 2961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_23 1859 2106 (by decide +kernel)) (Block.ok.part holds24_24 0 2961 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_22 875 3091) (Block.part data24_23 0 1859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 875 3091 (by decide +kernel)) (Block.ok.part holds24_23 0 1859 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_20 3848 117) (Block.add data24_21 (Block.part data24_22 0 875)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 3848 117 (by decide +kernel)) (Block.ok.add holds24_21 (Block.ok.part holds24_22 0 875 (by decide +kernel))))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part data24_19 2880 1085) (Block.part data24_20 0 3848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 2880 1085 (by decide +kernel)) (Block.ok.part holds24_20 0 3848 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_18 2123 1842) (Block.part data24_19 0 2880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 2123 1842 (by decide +kernel)) (Block.ok.part holds24_19 0 2880 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_17 1476 2489) (Block.part data24_18 0 2123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 1476 2489 (by decide +kernel)) (Block.ok.part holds24_18 0 2123 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_16 683 3283) (Block.part data24_17 0 1476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 683 3283 (by decide +kernel)) (Block.ok.part holds24_17 0 1476 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_15 101 3864) (Block.part data24_16 0 683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 101 3864 (by decide +kernel)) (Block.ok.part holds24_16 0 683 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_13 3476 489) (Block.add data24_14 (Block.part data24_15 0 101)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 3476 489 (by decide +kernel)) (Block.ok.add holds24_14 (Block.ok.part holds24_15 0 101 (by decide +kernel))))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_12 2801 1164) (Block.part data24_13 0 3476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 2801 1164 (by decide +kernel)) (Block.ok.part holds24_13 0 3476 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_11 2053 1913) (Block.part data24_12 0 2801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 2053 1913 (by decide +kernel)) (Block.ok.part holds24_12 0 2801 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_10 1006 2959) (Block.part data24_11 0 2053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 1006 2959 (by decide +kernel)) (Block.ok.part holds24_11 0 2053 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_8 3827 138) (Block.add data24_9 (Block.part data24_10 0 1006)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3827 138 (by decide +kernel)) (Block.ok.add holds24_9 (Block.ok.part holds24_10 0 1006 (by decide +kernel))))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 2930 1035) (Block.part data24_8 0 3827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 2930 1035 (by decide +kernel)) (Block.ok.part holds24_8 0 3827 (by decide +kernel)))
