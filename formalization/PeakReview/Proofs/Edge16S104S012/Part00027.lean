module

public import PeakReview.Proofs.Edge16S104S012.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,045 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_26 2470 1545) (Block.part data7_27 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 2470 1545 (by decide +kernel)) (Block.ok.part holds7_27 0 2787 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_25 2076 1939) (Block.part data7_26 0 2470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 2076 1939 (by decide +kernel)) (Block.ok.part holds7_26 0 2470 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_24 1692 2324) (Block.part data7_25 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 1692 2324 (by decide +kernel)) (Block.ok.part holds7_25 0 2076 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_23 1320 2695) (Block.part data7_24 0 1692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 1320 2695 (by decide +kernel)) (Block.ok.part holds7_24 0 1692 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_22 838 3177) (Block.part data7_23 0 1320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 838 3177 (by decide +kernel)) (Block.ok.part holds7_23 0 1320 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_21 246 3770) (Block.part data7_22 0 838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 246 3770 (by decide +kernel)) (Block.ok.part holds7_22 0 838 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_19 3767 248) (Block.add data7_20 (Block.part data7_21 0 246)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 3767 248 (by decide +kernel)) (Block.ok.add holds7_20 (Block.ok.part holds7_21 0 246 (by decide +kernel))))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_18 3373 643) (Block.part data7_19 0 3767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 3373 643 (by decide +kernel)) (Block.ok.part holds7_19 0 3767 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_17 3068 947) (Block.part data7_18 0 3373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 3068 947 (by decide +kernel)) (Block.ok.part holds7_18 0 3373 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_16 2753 1262) (Block.part data7_17 0 3068))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 2753 1262 (by decide +kernel)) (Block.ok.part holds7_17 0 3068 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_15 2385 1631) (Block.part data7_16 0 2753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2385 1631 (by decide +kernel)) (Block.ok.part holds7_16 0 2753 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_14 1965 2050) (Block.part data7_15 0 2385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 1965 2050 (by decide +kernel)) (Block.ok.part holds7_15 0 2385 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_13 1600 2415) (Block.part data7_14 0 1965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1600 2415 (by decide +kernel)) (Block.ok.part holds7_14 0 1965 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_12 1107 2909) (Block.part data7_13 0 1600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1107 2909 (by decide +kernel)) (Block.ok.part holds7_13 0 1600 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_11 591 3424) (Block.part data7_12 0 1107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 591 3424 (by decide +kernel)) (Block.ok.part holds7_12 0 1107 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_10 181 3834) (Block.part data7_11 0 591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 181 3834 (by decide +kernel)) (Block.ok.part holds7_11 0 591 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 3717 298) (Block.add data7_9 (Block.part data7_10 0 181)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3717 298 (by decide +kernel)) (Block.ok.add holds7_9 (Block.ok.part holds7_10 0 181 (by decide +kernel))))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 3273 742) (Block.part data7_8 0 3717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3273 742 (by decide +kernel)) (Block.ok.part holds7_8 0 3717 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 2829 1187) (Block.part data7_7 0 3273))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2829 1187 (by decide +kernel)) (Block.ok.part holds7_7 0 3273 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 2354 1661) (Block.part data7_6 0 2829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2354 1661 (by decide +kernel)) (Block.ok.part holds7_6 0 2829 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 1941 2074) (Block.part data7_5 0 2354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1941 2074 (by decide +kernel)) (Block.ok.part holds7_5 0 2354 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 1476 2540) (Block.part data7_4 0 1941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1476 2540 (by decide +kernel)) (Block.ok.part holds7_4 0 1941 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 914 3101) (Block.part data7_3 0 1476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 914 3101 (by decide +kernel)) (Block.ok.part holds7_3 0 1476 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 447 3568) (Block.part data7_2 0 914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 447 3568 (by decide +kernel)) (Block.ok.part holds7_2 0 914 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 447 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_29 3329 654) data6_30)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_29 3329 654 (by decide +kernel)) holds6_30)

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_28 2610 1374) (Block.part data6_29 0 3329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 2610 1374 (by decide +kernel)) (Block.ok.part holds6_29 0 3329 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_27 1659 2324) (Block.part data6_28 0 2610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 1659 2324 (by decide +kernel)) (Block.ok.part holds6_28 0 2610 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_26 776 3207) (Block.part data6_27 0 1659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 776 3207 (by decide +kernel)) (Block.ok.part holds6_27 0 1659 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_24 3902 81) (Block.add data6_25 (Block.part data6_26 0 776)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 3902 81 (by decide +kernel)) (Block.ok.add holds6_25 (Block.ok.part holds6_26 0 776 (by decide +kernel))))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_23 2916 1068) (Block.part data6_24 0 3902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 2916 1068 (by decide +kernel)) (Block.ok.part holds6_24 0 3902 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_22 2029 1954) (Block.part data6_23 0 2916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 2029 1954 (by decide +kernel)) (Block.ok.part holds6_23 0 2916 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_21 1074 2909) (Block.part data6_22 0 2029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 1074 2909 (by decide +kernel)) (Block.ok.part holds6_22 0 2029 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_20 15 3969) (Block.part data6_21 0 1074))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 15 3969 (by decide +kernel)) (Block.ok.part holds6_21 0 1074 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_18 2954 1030) (Block.add data6_19 (Block.part data6_20 0 15)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2954 1030 (by decide +kernel)) (Block.ok.add holds6_19 (Block.ok.part holds6_20 0 15 (by decide +kernel))))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_17 1986 1997) (Block.part data6_18 0 2954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1986 1997 (by decide +kernel)) (Block.ok.part holds6_18 0 2954 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_16 1064 2919) (Block.part data6_17 0 1986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1064 2919 (by decide +kernel)) (Block.ok.part holds6_17 0 1986 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_15 12 3972) (Block.part data6_16 0 1064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 12 3972 (by decide +kernel)) (Block.ok.part holds6_16 0 1064 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_13 3010 973) (Block.add data6_14 (Block.part data6_15 0 12)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3010 973 (by decide +kernel)) (Block.ok.add holds6_14 (Block.ok.part holds6_15 0 12 (by decide +kernel))))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_12 2099 1885) (Block.part data6_13 0 3010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2099 1885 (by decide +kernel)) (Block.ok.part holds6_13 0 3010 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_11 1128 2855) (Block.part data6_12 0 2099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1128 2855 (by decide +kernel)) (Block.ok.part holds6_12 0 2099 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_10 99 3885) (Block.part data6_11 0 1128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 99 3885 (by decide +kernel)) (Block.ok.part holds6_11 0 1128 (by decide +kernel)))
