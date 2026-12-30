module

public import PeakReview.Proofs.Edge16S048.Part00069

/-! Terminal root 16. The kernel checks every transition on 164,663 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_25 2613 1416) (Block.part data18_26 0 3545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 2613 1416 (by decide +kernel)) (Block.ok.part holds18_26 0 3545 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_24 1711 2319) (Block.part data18_25 0 2613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 1711 2319 (by decide +kernel)) (Block.ok.part holds18_25 0 2613 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_23 872 3157) (Block.part data18_24 0 1711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_23 872 3157 (by decide +kernel)) (Block.ok.part holds18_24 0 1711 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_21 3925 104) (Block.add data18_22 (Block.part data18_23 0 872)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 3925 104 (by decide +kernel)) (Block.ok.add holds18_22 (Block.ok.part holds18_23 0 872 (by decide +kernel))))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_20 2922 1108) (Block.part data18_21 0 3925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 2922 1108 (by decide +kernel)) (Block.ok.part holds18_21 0 3925 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_19 1884 2145) (Block.part data18_20 0 2922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1884 2145 (by decide +kernel)) (Block.ok.part holds18_20 0 2922 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 1017 3013) (Block.part data18_19 0 1884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1017 3013 (by decide +kernel)) (Block.ok.part holds18_19 0 1884 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_17 68 3961) (Block.part data18_18 0 1017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 68 3961 (by decide +kernel)) (Block.ok.part holds18_18 0 1017 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_15 3180 849) (Block.add data18_16 (Block.part data18_17 0 68)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 3180 849 (by decide +kernel)) (Block.ok.add holds18_16 (Block.ok.part holds18_17 0 68 (by decide +kernel))))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 2390 1640) (Block.part data18_15 0 3180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 2390 1640 (by decide +kernel)) (Block.ok.part holds18_15 0 3180 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 1623 2407) (Block.part data18_14 0 2390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1623 2407 (by decide +kernel)) (Block.ok.part holds18_14 0 2390 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 762 3267) (Block.part data18_13 0 1623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 762 3267 (by decide +kernel)) (Block.ok.part holds18_13 0 1623 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 3923 106) (Block.add data18_11 (Block.part data18_12 0 762)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 3923 106 (by decide +kernel)) (Block.ok.add holds18_11 (Block.ok.part holds18_12 0 762 (by decide +kernel))))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 3127 903) (Block.part data18_10 0 3923))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 3127 903 (by decide +kernel)) (Block.ok.part holds18_10 0 3923 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 2235 1794) (Block.part data18_9 0 3127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2235 1794 (by decide +kernel)) (Block.ok.part holds18_9 0 3127 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 1507 2523) (Block.part data18_8 0 2235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1507 2523 (by decide +kernel)) (Block.ok.part holds18_8 0 2235 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 719 3310) (Block.part data18_7 0 1507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 719 3310 (by decide +kernel)) (Block.ok.part holds18_7 0 1507 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 3971 58) (Block.add data18_5 (Block.part data18_6 0 719)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3971 58 (by decide +kernel)) (Block.ok.add holds18_5 (Block.ok.part holds18_6 0 719 (by decide +kernel))))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3099 931) (Block.part data18_4 0 3971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3099 931 (by decide +kernel)) (Block.ok.part holds18_4 0 3971 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2169 1860) (Block.part data18_3 0 3099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2169 1860 (by decide +kernel)) (Block.ok.part holds18_3 0 3099 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1160 2870) (Block.part data18_2 0 2169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1160 2870 (by decide +kernel)) (Block.ok.part holds18_2 0 2169 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1160 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_32 3118 815) data17_33)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 3118 815 (by decide +kernel)) holds17_33)

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_31 2073 1860) (Block.part data17_32 0 3118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 2073 1860 (by decide +kernel)) (Block.ok.part holds17_32 0 3118 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_30 1045 2887) (Block.part data17_31 0 2073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 1045 2887 (by decide +kernel)) (Block.ok.part holds17_31 0 2073 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 3932 1) (Block.add data17_29 (Block.part data17_30 0 1045)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 3932 1 (by decide +kernel)) (Block.ok.add holds17_29 (Block.ok.part holds17_30 0 1045 (by decide +kernel))))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 2786 1146) (Block.part data17_28 0 3932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 2786 1146 (by decide +kernel)) (Block.ok.part holds17_28 0 3932 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_26 1483 2450) (Block.part data17_27 0 2786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 1483 2450 (by decide +kernel)) (Block.ok.part holds17_27 0 2786 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_25 229 3704) (Block.part data17_26 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 229 3704 (by decide +kernel)) (Block.ok.part holds17_26 0 1483 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 2877 1056) (Block.add data17_24 (Block.part data17_25 0 229)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 2877 1056 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 229 (by decide +kernel))))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 1597 2336) (Block.part data17_23 0 2877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1597 2336 (by decide +kernel)) (Block.ok.part holds17_23 0 2877 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_21 279 3653) (Block.part data17_22 0 1597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 279 3653 (by decide +kernel)) (Block.ok.part holds17_22 0 1597 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 2851 1082) (Block.add data17_20 (Block.part data17_21 0 279)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 2851 1082 (by decide +kernel)) (Block.ok.add holds17_20 (Block.ok.part holds17_21 0 279 (by decide +kernel))))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 1502 2430) (Block.part data17_19 0 2851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 1502 2430 (by decide +kernel)) (Block.ok.part holds17_19 0 2851 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_17 245 3688) (Block.part data17_18 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 245 3688 (by decide +kernel)) (Block.ok.part holds17_18 0 1502 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 2913 1019) (Block.add data17_16 (Block.part data17_17 0 245)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2913 1019 (by decide +kernel)) (Block.ok.add holds17_16 (Block.ok.part holds17_17 0 245 (by decide +kernel))))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 1689 2244) (Block.part data17_15 0 2913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1689 2244 (by decide +kernel)) (Block.ok.part holds17_15 0 2913 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 542 3391) (Block.part data17_14 0 1689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 542 3391 (by decide +kernel)) (Block.ok.part holds17_14 0 1689 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 3352 581) (Block.add data17_12 (Block.part data17_13 0 542)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3352 581 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 542 (by decide +kernel))))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 2227 1706) (Block.part data17_11 0 3352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 2227 1706 (by decide +kernel)) (Block.ok.part holds17_11 0 3352 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 1148 2784) (Block.part data17_10 0 2227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 1148 2784 (by decide +kernel)) (Block.ok.part holds17_10 0 2227 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 3851 82) (Block.add data17_8 (Block.part data17_9 0 1148)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3851 82 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 1148 (by decide +kernel))))
