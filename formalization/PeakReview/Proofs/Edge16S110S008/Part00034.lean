module

public import PeakReview.Proofs.Edge16S110S008.Part00027

/-! Terminal root 16. The kernel checks every transition on 165,820 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_11 3753 180) (Block.add data7_12 (Block.part data7_13 0 203)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 3753 180 (by decide +kernel)) (Block.ok.add holds7_12 (Block.ok.part holds7_13 0 203 (by decide +kernel))))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_10 3436 497) (Block.part data7_11 0 3753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 3436 497 (by decide +kernel)) (Block.ok.part holds7_11 0 3753 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_9 3159 774) (Block.part data7_10 0 3436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3159 774 (by decide +kernel)) (Block.ok.part holds7_10 0 3436 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 2867 1066) (Block.part data7_9 0 3159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2867 1066 (by decide +kernel)) (Block.ok.part holds7_9 0 3159 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 2684 1249) (Block.part data7_8 0 2867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2684 1249 (by decide +kernel)) (Block.ok.part holds7_8 0 2867 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 2409 1523) (Block.part data7_7 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2409 1523 (by decide +kernel)) (Block.ok.part holds7_7 0 2684 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 2134 1799) (Block.part data7_6 0 2409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2134 1799 (by decide +kernel)) (Block.ok.part holds7_6 0 2409 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 1741 2192) (Block.part data7_5 0 2134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1741 2192 (by decide +kernel)) (Block.ok.part holds7_5 0 2134 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 1190 2743) (Block.part data7_4 0 1741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1190 2743 (by decide +kernel)) (Block.ok.part holds7_4 0 1741 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 703 3230) (Block.part data7_3 0 1190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 703 3230 (by decide +kernel)) (Block.ok.part holds7_3 0 1190 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 325 3608) (Block.part data7_2 0 703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 325 3608 (by decide +kernel)) (Block.ok.part holds7_2 0 703 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 325 (by decide +kernel)))

theorem holds5_30 : Block.ok 16 data5_30 :=
  Block.pass (b := (Block.add (Block.part data6_35 3181 776) data6_36)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_35 3181 776 (by decide +kernel)) holds6_36)

theorem holds5_29 : Block.ok 16 data5_29 :=
  Block.pass (b := (Block.add (Block.part data6_34 2352 1605) (Block.part data6_35 0 3181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_34 2352 1605 (by decide +kernel)) (Block.ok.part holds6_35 0 3181 (by decide +kernel)))

theorem holds5_28 : Block.ok 16 data5_28 :=
  Block.pass (b := (Block.add (Block.part data6_33 1427 2530) (Block.part data6_34 0 2352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_33 1427 2530 (by decide +kernel)) (Block.ok.part holds6_34 0 2352 (by decide +kernel)))

theorem holds5_27 : Block.ok 16 data5_27 :=
  Block.pass (b := (Block.add (Block.part data6_32 595 3362) (Block.part data6_33 0 1427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_32 595 3362 (by decide +kernel)) (Block.ok.part holds6_33 0 1427 (by decide +kernel)))

theorem holds5_26 : Block.ok 16 data5_26 :=
  Block.pass (b := (Block.add (Block.part data6_30 3769 189) (Block.add data6_31 (Block.part data6_32 0 595)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_30 3769 189 (by decide +kernel)) (Block.ok.add holds6_31 (Block.ok.part holds6_32 0 595 (by decide +kernel))))

theorem holds5_25 : Block.ok 16 data5_25 :=
  Block.pass (b := (Block.add (Block.part data6_29 2992 965) (Block.part data6_30 0 3769))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_29 2992 965 (by decide +kernel)) (Block.ok.part holds6_30 0 3769 (by decide +kernel)))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_28 2279 1678) (Block.part data6_29 0 2992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 2279 1678 (by decide +kernel)) (Block.ok.part holds6_29 0 2992 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_27 1596 2361) (Block.part data6_28 0 2279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 1596 2361 (by decide +kernel)) (Block.ok.part holds6_28 0 2279 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_26 892 3065) (Block.part data6_27 0 1596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 892 3065 (by decide +kernel)) (Block.ok.part holds6_27 0 1596 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_25 247 3710) (Block.part data6_26 0 892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 247 3710 (by decide +kernel)) (Block.ok.part holds6_26 0 892 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_23 3448 509) (Block.add data6_24 (Block.part data6_25 0 247)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 3448 509 (by decide +kernel)) (Block.ok.add holds6_24 (Block.ok.part holds6_25 0 247 (by decide +kernel))))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_22 2582 1375) (Block.part data6_23 0 3448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 2582 1375 (by decide +kernel)) (Block.ok.part holds6_23 0 3448 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_21 1778 2179) (Block.part data6_22 0 2582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 1778 2179 (by decide +kernel)) (Block.ok.part holds6_22 0 2582 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_20 1093 2864) (Block.part data6_21 0 1778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 1093 2864 (by decide +kernel)) (Block.ok.part holds6_21 0 1778 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_19 333 3624) (Block.part data6_20 0 1093))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 333 3624 (by decide +kernel)) (Block.ok.part holds6_20 0 1093 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 3599 358) (Block.add data6_18 (Block.part data6_19 0 333)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 3599 358 (by decide +kernel)) (Block.ok.add holds6_18 (Block.ok.part holds6_19 0 333 (by decide +kernel))))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 2784 1173) (Block.part data6_17 0 3599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 2784 1173 (by decide +kernel)) (Block.ok.part holds6_17 0 3599 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_15 1956 2001) (Block.part data6_16 0 2784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 1956 2001 (by decide +kernel)) (Block.ok.part holds6_16 0 2784 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_14 1220 2737) (Block.part data6_15 0 1956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 1220 2737 (by decide +kernel)) (Block.ok.part holds6_15 0 1956 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_13 478 3479) (Block.part data6_14 0 1220))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 478 3479 (by decide +kernel)) (Block.ok.part holds6_14 0 1220 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 3655 302) (Block.add data6_12 (Block.part data6_13 0 478)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 3655 302 (by decide +kernel)) (Block.ok.add holds6_12 (Block.ok.part holds6_13 0 478 (by decide +kernel))))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 2761 1196) (Block.part data6_11 0 3655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2761 1196 (by decide +kernel)) (Block.ok.part holds6_11 0 3655 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 1974 1983) (Block.part data6_10 0 2761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1974 1983 (by decide +kernel)) (Block.ok.part holds6_10 0 2761 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 1172 2785) (Block.part data6_9 0 1974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1172 2785 (by decide +kernel)) (Block.ok.part holds6_9 0 1974 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 474 3483) (Block.part data6_8 0 1172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 474 3483 (by decide +kernel)) (Block.ok.part holds6_8 0 1172 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 3569 388) (Block.add data6_6 (Block.part data6_7 0 474)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3569 388 (by decide +kernel)) (Block.ok.add holds6_6 (Block.ok.part holds6_7 0 474 (by decide +kernel))))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 2840 1117) (Block.part data6_5 0 3569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2840 1117 (by decide +kernel)) (Block.ok.part holds6_5 0 3569 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 2144 1813) (Block.part data6_4 0 2840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2144 1813 (by decide +kernel)) (Block.ok.part holds6_4 0 2840 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1456 2501) (Block.part data6_3 0 2144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1456 2501 (by decide +kernel)) (Block.ok.part holds6_3 0 2144 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 697 3260) (Block.part data6_2 0 1456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 697 3260 (by decide +kernel)) (Block.ok.part holds6_2 0 1456 (by decide +kernel)))
