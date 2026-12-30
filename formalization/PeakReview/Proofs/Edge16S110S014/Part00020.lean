module

public import PeakReview.Proofs.Edge16S110S014.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,172 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 2625 1286) (Block.part data9_5 0 1671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2625 1286 (by decide +kernel)) (Block.ok.part holds9_5 0 1671 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_3 3435 477) (Block.part data9_4 0 2625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3435 477 (by decide +kernel)) (Block.ok.part holds9_4 0 2625 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_3 377 3058)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 377 3058 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 1159 2752) (Block.part data9_3 0 377))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1159 2752 (by decide +kernel)) (Block.ok.part holds9_3 0 377 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 1937 1975) (Block.part data9_2 0 1159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1937 1975 (by decide +kernel)) (Block.ok.part holds9_2 0 1159 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2839 1072) (Block.part data9_1 0 1937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2839 1072 (by decide +kernel)) (Block.ok.part holds9_1 0 1937 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2839)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2839 (by decide +kernel))

theorem holds7_37 : Block.ok 16 data7_37 :=
  Block.pass (b := (Block.add (Block.part data8_38 3319 626) data8_39)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_38 3319 626 (by decide +kernel)) holds8_39)

theorem holds7_36 : Block.ok 16 data7_36 :=
  Block.pass (b := (Block.add (Block.part data8_37 2723 1223) (Block.part data8_38 0 3319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_37 2723 1223 (by decide +kernel)) (Block.ok.part holds8_38 0 3319 (by decide +kernel)))

theorem holds7_35 : Block.ok 16 data7_35 :=
  Block.pass (b := (Block.add (Block.part data8_36 2126 1819) (Block.part data8_37 0 2723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_36 2126 1819 (by decide +kernel)) (Block.ok.part holds8_37 0 2723 (by decide +kernel)))

theorem holds7_34 : Block.ok 16 data7_34 :=
  Block.pass (b := (Block.add (Block.part data8_35 1557 2389) (Block.part data8_36 0 2126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_35 1557 2389 (by decide +kernel)) (Block.ok.part holds8_36 0 2126 (by decide +kernel)))

theorem holds7_33 : Block.ok 16 data7_33 :=
  Block.pass (b := (Block.add (Block.part data8_34 1053 2892) (Block.part data8_35 0 1557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_34 1053 2892 (by decide +kernel)) (Block.ok.part holds8_35 0 1557 (by decide +kernel)))

theorem holds7_32 : Block.ok 16 data7_32 :=
  Block.pass (b := (Block.add (Block.part data8_33 593 3353) (Block.part data8_34 0 1053))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_33 593 3353 (by decide +kernel)) (Block.ok.part holds8_34 0 1053 (by decide +kernel)))

theorem holds7_31 : Block.ok 16 data7_31 :=
  Block.pass (b := (Block.add (Block.part data8_32 165 3780) (Block.part data8_33 0 593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_32 165 3780 (by decide +kernel)) (Block.ok.part holds8_33 0 593 (by decide +kernel)))

theorem holds7_30 : Block.ok 16 data7_30 :=
  Block.pass (b := (Block.add (Block.part data8_30 3772 173) (Block.add data8_31 (Block.part data8_32 0 165)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_30 3772 173 (by decide +kernel)) (Block.ok.add holds8_31 (Block.ok.part holds8_32 0 165 (by decide +kernel))))

theorem holds7_29 : Block.ok 16 data7_29 :=
  Block.pass (b := (Block.add (Block.part data8_29 3642 304) (Block.part data8_30 0 3772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_29 3642 304 (by decide +kernel)) (Block.ok.part holds8_30 0 3772 (by decide +kernel)))

theorem holds7_28 : Block.ok 16 data7_28 :=
  Block.pass (b := (Block.add (Block.part data8_28 3274 671) (Block.part data8_29 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_28 3274 671 (by decide +kernel)) (Block.ok.part holds8_29 0 3642 (by decide +kernel)))

theorem holds7_27 : Block.ok 16 data7_27 :=
  Block.pass (b := (Block.add (Block.part data8_27 3017 929) (Block.part data8_28 0 3274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_27 3017 929 (by decide +kernel)) (Block.ok.part holds8_28 0 3274 (by decide +kernel)))

theorem holds7_26 : Block.ok 16 data7_26 :=
  Block.pass (b := (Block.add (Block.part data8_26 2870 1075) (Block.part data8_27 0 3017))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_26 2870 1075 (by decide +kernel)) (Block.ok.part holds8_27 0 3017 (by decide +kernel)))

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_25 2607 1339) (Block.part data8_26 0 2870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_25 2607 1339 (by decide +kernel)) (Block.ok.part holds8_26 0 2870 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_24 2536 1409) (Block.part data8_25 0 2607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_24 2536 1409 (by decide +kernel)) (Block.ok.part holds8_25 0 2607 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_23 2469 1477) (Block.part data8_24 0 2536))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_23 2469 1477 (by decide +kernel)) (Block.ok.part holds8_24 0 2536 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_22 2484 1461) (Block.part data8_23 0 2469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_22 2484 1461 (by decide +kernel)) (Block.ok.part holds8_23 0 2469 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_21 2549 1397) (Block.part data8_22 0 2484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 2549 1397 (by decide +kernel)) (Block.ok.part holds8_22 0 2484 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_20 2559 1386) (Block.part data8_21 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 2559 1386 (by decide +kernel)) (Block.ok.part holds8_21 0 2549 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_19 2479 1466) (Block.part data8_20 0 2559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 2479 1466 (by decide +kernel)) (Block.ok.part holds8_20 0 2559 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_18 2327 1619) (Block.part data8_19 0 2479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 2327 1619 (by decide +kernel)) (Block.ok.part holds8_19 0 2479 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_17 2134 1811) (Block.part data8_18 0 2327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2134 1811 (by decide +kernel)) (Block.ok.part holds8_18 0 2327 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_16 1986 1960) (Block.part data8_17 0 2134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 1986 1960 (by decide +kernel)) (Block.ok.part holds8_17 0 2134 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_15 1709 2236) (Block.part data8_16 0 1986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 1709 2236 (by decide +kernel)) (Block.ok.part holds8_16 0 1986 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_14 1618 2328) (Block.part data8_15 0 1709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 1618 2328 (by decide +kernel)) (Block.ok.part holds8_15 0 1709 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_13 1419 2526) (Block.part data8_14 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 1419 2526 (by decide +kernel)) (Block.ok.part holds8_14 0 1618 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_12 1193 2753) (Block.part data8_13 0 1419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1193 2753 (by decide +kernel)) (Block.ok.part holds8_13 0 1419 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_11 1035 2910) (Block.part data8_12 0 1193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1035 2910 (by decide +kernel)) (Block.ok.part holds8_12 0 1193 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_10 975 2971) (Block.part data8_11 0 1035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 975 2971 (by decide +kernel)) (Block.ok.part holds8_11 0 1035 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_9 819 3126) (Block.part data8_10 0 975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 819 3126 (by decide +kernel)) (Block.ok.part holds8_10 0 975 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_8 767 3179) (Block.part data8_9 0 819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 767 3179 (by decide +kernel)) (Block.ok.part holds8_9 0 819 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_7 630 3315) (Block.part data8_8 0 767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 630 3315 (by decide +kernel)) (Block.ok.part holds8_8 0 767 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_6 458 3488) (Block.part data8_7 0 630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 458 3488 (by decide +kernel)) (Block.ok.part holds8_7 0 630 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_5 333 3612) (Block.part data8_6 0 458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 333 3612 (by decide +kernel)) (Block.ok.part holds8_6 0 458 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_4 228 3718) (Block.part data8_5 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 228 3718 (by decide +kernel)) (Block.ok.part holds8_5 0 333 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 162 3783) (Block.part data8_4 0 228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 162 3783 (by decide +kernel)) (Block.ok.part holds8_4 0 228 (by decide +kernel)))
