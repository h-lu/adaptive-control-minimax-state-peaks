module

public import PeakReview.Proofs.Edge16S051.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,061 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_34 1994 2012) (Block.part data23_35 0 1592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_34 1994 2012 (by decide +kernel)) (Block.ok.part holds23_35 0 1592 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_33 2240 1765) (Block.part data23_34 0 1994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_33 2240 1765 (by decide +kernel)) (Block.ok.part holds23_34 0 1994 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_32 2506 1500) (Block.part data23_33 0 2240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_32 2506 1500 (by decide +kernel)) (Block.ok.part holds23_33 0 2240 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_31 2753 1252) (Block.part data23_32 0 2506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_31 2753 1252 (by decide +kernel)) (Block.ok.part holds23_32 0 2506 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_30 2858 1148) (Block.part data23_31 0 2753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_30 2858 1148 (by decide +kernel)) (Block.ok.part holds23_31 0 2753 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_29 2767 1238) (Block.part data23_30 0 2858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 2767 1238 (by decide +kernel)) (Block.ok.part holds23_30 0 2858 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_28 2672 1334) (Block.part data23_29 0 2767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 2672 1334 (by decide +kernel)) (Block.ok.part holds23_29 0 2767 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_27 2813 1192) (Block.part data23_28 0 2672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 2813 1192 (by decide +kernel)) (Block.ok.part holds23_28 0 2672 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_26 2948 1058) (Block.part data23_27 0 2813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 2948 1058 (by decide +kernel)) (Block.ok.part holds23_27 0 2813 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_25 2980 1026) (Block.part data23_26 0 2948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 2980 1026 (by decide +kernel)) (Block.ok.part holds23_26 0 2948 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_24 2872 1133) (Block.part data23_25 0 2980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 2872 1133 (by decide +kernel)) (Block.ok.part holds23_25 0 2980 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_23 2836 1170) (Block.part data23_24 0 2872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 2836 1170 (by decide +kernel)) (Block.ok.part holds23_24 0 2872 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_22 2836 1169) (Block.part data23_23 0 2836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 2836 1169 (by decide +kernel)) (Block.ok.part holds23_23 0 2836 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_21 2774 1232) (Block.part data23_22 0 2836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 2774 1232 (by decide +kernel)) (Block.ok.part holds23_22 0 2836 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_20 2734 1271) (Block.part data23_21 0 2774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 2734 1271 (by decide +kernel)) (Block.ok.part holds23_21 0 2774 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.add (Block.part data23_19 2655 1351) (Block.part data23_20 0 2734))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 2655 1351 (by decide +kernel)) (Block.ok.part holds23_20 0 2734 (by decide +kernel)))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_18 2512 1493) (Block.part data23_19 0 2655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 2512 1493 (by decide +kernel)) (Block.ok.part holds23_19 0 2655 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_17 2347 1659) (Block.part data23_18 0 2512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 2347 1659 (by decide +kernel)) (Block.ok.part holds23_18 0 2512 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_16 2254 1752) (Block.part data23_17 0 2347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 2254 1752 (by decide +kernel)) (Block.ok.part holds23_17 0 2347 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_15 2103 1902) (Block.part data23_16 0 2254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 2103 1902 (by decide +kernel)) (Block.ok.part holds23_16 0 2254 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_14 2098 1908) (Block.part data23_15 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 2098 1908 (by decide +kernel)) (Block.ok.part holds23_15 0 2103 (by decide +kernel)))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_13 2047 1958) (Block.part data23_14 0 2098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 2047 1958 (by decide +kernel)) (Block.ok.part holds23_14 0 2098 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_12 1870 2136) (Block.part data23_13 0 2047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 1870 2136 (by decide +kernel)) (Block.ok.part holds23_13 0 2047 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_11 1721 2284) (Block.part data23_12 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 1721 2284 (by decide +kernel)) (Block.ok.part holds23_12 0 1870 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_10 1560 2446) (Block.part data23_11 0 1721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 1560 2446 (by decide +kernel)) (Block.ok.part holds23_11 0 1721 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_9 1392 2613) (Block.part data23_10 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1392 2613 (by decide +kernel)) (Block.ok.part holds23_10 0 1560 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_8 1314 2692) (Block.part data23_9 0 1392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1314 2692 (by decide +kernel)) (Block.ok.part holds23_9 0 1392 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_7 1217 2789) (Block.part data23_8 0 1314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1217 2789 (by decide +kernel)) (Block.ok.part holds23_8 0 1314 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_6 929 3076) (Block.part data23_7 0 1217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 929 3076 (by decide +kernel)) (Block.ok.part holds23_7 0 1217 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_5 796 3210) (Block.part data23_6 0 929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 796 3210 (by decide +kernel)) (Block.ok.part holds23_6 0 929 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_4 633 3372) (Block.part data23_5 0 796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 633 3372 (by decide +kernel)) (Block.ok.part holds23_5 0 796 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_3 568 3438) (Block.part data23_4 0 633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 568 3438 (by decide +kernel)) (Block.ok.part holds23_4 0 633 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_2 481 3524) (Block.part data23_3 0 568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 481 3524 (by decide +kernel)) (Block.ok.part holds23_3 0 568 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_1 299 3707) (Block.part data23_2 0 481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 299 3707 (by decide +kernel)) (Block.ok.part holds23_2 0 481 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.add data23_0 (Block.part data23_1 0 299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds23_0 (Block.ok.part holds23_1 0 299 (by decide +kernel)))

theorem holds21_56 : Block.ok 16 data21_56 :=
  Block.pass (b := (Block.part data22_52 248 3732)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_52 248 3732 (by decide +kernel))

theorem holds21_55 : Block.ok 16 data21_55 :=
  Block.pass (b := (Block.add (Block.part data22_51 142 3838) (Block.part data22_52 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_51 142 3838 (by decide +kernel)) (Block.ok.part holds22_52 0 248 (by decide +kernel)))

theorem holds21_54 : Block.ok 16 data21_54 :=
  Block.pass (b := (Block.add (Block.part data22_50 189 3791) (Block.part data22_51 0 142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_50 189 3791 (by decide +kernel)) (Block.ok.part holds22_51 0 142 (by decide +kernel)))

theorem holds21_53 : Block.ok 16 data21_53 :=
  Block.pass (b := (Block.add (Block.part data22_49 467 3513) (Block.part data22_50 0 189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_49 467 3513 (by decide +kernel)) (Block.ok.part holds22_50 0 189 (by decide +kernel)))

theorem holds21_52 : Block.ok 16 data21_52 :=
  Block.pass (b := (Block.add (Block.part data22_48 741 3238) (Block.part data22_49 0 467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_48 741 3238 (by decide +kernel)) (Block.ok.part holds22_49 0 467 (by decide +kernel)))

theorem holds21_51 : Block.ok 16 data21_51 :=
  Block.pass (b := (Block.add (Block.part data22_47 795 3185) (Block.part data22_48 0 741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_47 795 3185 (by decide +kernel)) (Block.ok.part holds22_48 0 741 (by decide +kernel)))

theorem holds21_50 : Block.ok 16 data21_50 :=
  Block.pass (b := (Block.add (Block.part data22_46 760 3220) (Block.part data22_47 0 795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_46 760 3220 (by decide +kernel)) (Block.ok.part holds22_47 0 795 (by decide +kernel)))
