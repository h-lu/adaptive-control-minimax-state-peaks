module

public import PeakReview.Proofs.Edge16S110S012.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,532 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_2 1724 1929)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1724 1929 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_1 3862 130) (Block.part data10_2 0 1724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3862 130 (by decide +kernel)) (Block.ok.part holds10_2 0 1724 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 1909 1953)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1909 1953 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 3971 21) (Block.part data10_1 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3971 21 (by decide +kernel)) (Block.ok.part holds10_1 0 1909 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1995 1976)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1995 1976 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1995)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1995 (by decide +kernel))

theorem holds8_34 : Block.ok 16 data8_34 :=
  Block.pass (b := (Block.part data9_24 1228 2665)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_24 1228 2665 (by decide +kernel))

theorem holds8_33 : Block.ok 16 data8_33 :=
  Block.pass (b := (Block.add (Block.part data9_23 2503 1389) (Block.part data9_24 0 1228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_23 2503 1389 (by decide +kernel)) (Block.ok.part holds9_24 0 1228 (by decide +kernel)))

theorem holds8_32 : Block.ok 16 data8_32 :=
  Block.pass (b := (Block.add (Block.part data9_22 3750 142) (Block.part data9_23 0 2503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_22 3750 142 (by decide +kernel)) (Block.ok.part holds9_23 0 2503 (by decide +kernel)))

theorem holds8_31 : Block.ok 16 data8_31 :=
  Block.pass (b := (Block.part data9_22 1099 2651)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_22 1099 2651 (by decide +kernel))

theorem holds8_30 : Block.ok 16 data8_30 :=
  Block.pass (b := (Block.add (Block.part data9_21 2345 1547) (Block.part data9_22 0 1099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 2345 1547 (by decide +kernel)) (Block.ok.part holds9_22 0 1099 (by decide +kernel)))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.add (Block.part data9_20 3568 324) (Block.part data9_21 0 2345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 3568 324 (by decide +kernel)) (Block.ok.part holds9_21 0 2345 (by decide +kernel)))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.part data9_20 1073 2495)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_20 1073 2495 (by decide +kernel))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.add (Block.part data9_19 2417 1475) (Block.part data9_20 0 1073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 2417 1475 (by decide +kernel)) (Block.ok.part holds9_20 0 1073 (by decide +kernel)))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_18 3664 228) (Block.part data9_19 0 2417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 3664 228 (by decide +kernel)) (Block.ok.part holds9_19 0 2417 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.part data9_18 852 2812)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_18 852 2812 (by decide +kernel))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_17 1775 2117) (Block.part data9_18 0 852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 1775 2117 (by decide +kernel)) (Block.ok.part holds9_18 0 852 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_16 2884 1009) (Block.part data9_17 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 2884 1009 (by decide +kernel)) (Block.ok.part holds9_17 0 1775 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.part data9_16 230 2654)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_16 230 2654 (by decide +kernel))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_15 1544 2348) (Block.part data9_16 0 230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 1544 2348 (by decide +kernel)) (Block.ok.part holds9_16 0 230 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_14 2954 938) (Block.part data9_15 0 1544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2954 938 (by decide +kernel)) (Block.ok.part holds9_15 0 1544 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.part data9_14 294 2660)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_14 294 2660 (by decide +kernel))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_13 1315 2577) (Block.part data9_14 0 294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1315 2577 (by decide +kernel)) (Block.ok.part holds9_14 0 294 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_12 2258 1634) (Block.part data9_13 0 1315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2258 1634 (by decide +kernel)) (Block.ok.part holds9_13 0 1315 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_11 3221 671) (Block.part data9_12 0 2258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3221 671 (by decide +kernel)) (Block.ok.part holds9_12 0 2258 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.part data9_11 505 2716)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_11 505 2716 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_10 1474 2418) (Block.part data9_11 0 505))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1474 2418 (by decide +kernel)) (Block.ok.part holds9_11 0 505 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_9 2417 1475) (Block.part data9_10 0 1474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2417 1475 (by decide +kernel)) (Block.ok.part holds9_10 0 1474 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 3489 404) (Block.part data9_9 0 2417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3489 404 (by decide +kernel)) (Block.ok.part holds9_9 0 2417 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.part data9_8 801 2688)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 801 2688 (by decide +kernel))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_7 2004 1888) (Block.part data9_8 0 801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2004 1888 (by decide +kernel)) (Block.ok.part holds9_8 0 801 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 3127 765) (Block.part data9_7 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3127 765 (by decide +kernel)) (Block.ok.part holds9_7 0 2004 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_6 281 2846)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_6 281 2846 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_5 1253 2639) (Block.part data9_6 0 281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 1253 2639 (by decide +kernel)) (Block.ok.part holds9_6 0 281 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 2207 1685) (Block.part data9_5 0 1253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2207 1685 (by decide +kernel)) (Block.ok.part holds9_5 0 1253 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 3145 747) (Block.part data9_4 0 2207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3145 747 (by decide +kernel)) (Block.ok.part holds9_4 0 2207 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_3 237 2908)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 237 2908 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 1189 2703) (Block.part data9_3 0 237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1189 2703 (by decide +kernel)) (Block.ok.part holds9_3 0 237 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 2108 1784) (Block.part data9_2 0 1189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2108 1784 (by decide +kernel)) (Block.ok.part holds9_2 0 1189 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 3001 891) (Block.part data9_1 0 2108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 3001 891 (by decide +kernel)) (Block.ok.part holds9_1 0 2108 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 3001)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 3001 (by decide +kernel))

theorem holds7_35 : Block.ok 16 data7_35 :=
  Block.pass (b := (Block.part data8_34 19 3902)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_34 19 3902 (by decide +kernel))
