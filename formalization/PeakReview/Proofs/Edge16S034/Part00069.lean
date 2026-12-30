module

public import PeakReview.Proofs.Edge16S034.Part00062

/-! Terminal root 16. The kernel checks every transition on 166,239 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S034
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_27 1533 2452) (Block.part data19_28 0 2284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 1533 2452 (by decide +kernel)) (Block.ok.part holds19_28 0 2284 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_26 933 3052) (Block.part data19_27 0 1533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 933 3052 (by decide +kernel)) (Block.ok.part holds19_27 0 1533 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_25 336 3649) (Block.part data19_26 0 933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 336 3649 (by decide +kernel)) (Block.ok.part holds19_26 0 933 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_23 3664 321) (Block.add data19_24 (Block.part data19_25 0 336)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3664 321 (by decide +kernel)) (Block.ok.add holds19_24 (Block.ok.part holds19_25 0 336 (by decide +kernel))))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_22 3150 836) (Block.part data19_23 0 3664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3150 836 (by decide +kernel)) (Block.ok.part holds19_23 0 3664 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_21 2544 1441) (Block.part data19_22 0 3150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2544 1441 (by decide +kernel)) (Block.ok.part holds19_22 0 3150 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_20 1956 2029) (Block.part data19_21 0 2544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1956 2029 (by decide +kernel)) (Block.ok.part holds19_21 0 2544 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_19 1528 2457) (Block.part data19_20 0 1956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 1528 2457 (by decide +kernel)) (Block.ok.part holds19_20 0 1956 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_18 1061 2924) (Block.part data19_19 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 1061 2924 (by decide +kernel)) (Block.ok.part holds19_19 0 1528 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_17 587 3399) (Block.part data19_18 0 1061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 587 3399 (by decide +kernel)) (Block.ok.part holds19_18 0 1061 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_16 58 3927) (Block.part data19_17 0 587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 58 3927 (by decide +kernel)) (Block.ok.part holds19_17 0 587 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_14 3435 550) (Block.add data19_15 (Block.part data19_16 0 58)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3435 550 (by decide +kernel)) (Block.ok.add holds19_15 (Block.ok.part holds19_16 0 58 (by decide +kernel))))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_13 2875 1110) (Block.part data19_14 0 3435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 2875 1110 (by decide +kernel)) (Block.ok.part holds19_14 0 3435 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_12 2444 1541) (Block.part data19_13 0 2875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2444 1541 (by decide +kernel)) (Block.ok.part holds19_13 0 2875 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_11 1863 2123) (Block.part data19_12 0 2444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1863 2123 (by decide +kernel)) (Block.ok.part holds19_12 0 2444 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_10 1293 2692) (Block.part data19_11 0 1863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1293 2692 (by decide +kernel)) (Block.ok.part holds19_11 0 1863 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_9 779 3206) (Block.part data19_10 0 1293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 779 3206 (by decide +kernel)) (Block.ok.part holds19_10 0 1293 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_8 40 3945) (Block.part data19_9 0 779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 40 3945 (by decide +kernel)) (Block.ok.part holds19_9 0 779 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 3506 479) (Block.add data19_7 (Block.part data19_8 0 40)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3506 479 (by decide +kernel)) (Block.ok.add holds19_7 (Block.ok.part holds19_8 0 40 (by decide +kernel))))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 3033 953) (Block.part data19_6 0 3506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3033 953 (by decide +kernel)) (Block.ok.part holds19_6 0 3506 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 2445 1540) (Block.part data19_5 0 3033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 2445 1540 (by decide +kernel)) (Block.ok.part holds19_5 0 3033 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 1917 2068) (Block.part data19_4 0 2445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 1917 2068 (by decide +kernel)) (Block.ok.part holds19_4 0 2445 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 1263 2722) (Block.part data19_3 0 1917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1263 2722 (by decide +kernel)) (Block.ok.part holds19_3 0 1917 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_1 685 3300) (Block.part data19_2 0 1263))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 685 3300 (by decide +kernel)) (Block.ok.part holds19_2 0 1263 (by decide +kernel)))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.add data19_0 (Block.part data19_1 0 685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds19_0 (Block.ok.part holds19_1 0 685 (by decide +kernel)))

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_38 2469 1481) data18_39)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_38 2469 1481 (by decide +kernel)) holds18_39)

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_37 1053 2897) (Block.part data18_38 0 2469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_37 1053 2897 (by decide +kernel)) (Block.ok.part holds18_38 0 2469 (by decide +kernel)))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_35 3677 273) (Block.add data18_36 (Block.part data18_37 0 1053)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_35 3677 273 (by decide +kernel)) (Block.ok.add holds18_36 (Block.ok.part holds18_37 0 1053 (by decide +kernel))))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_34 2218 1732) (Block.part data18_35 0 3677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 2218 1732 (by decide +kernel)) (Block.ok.part holds18_35 0 3677 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_33 987 2963) (Block.part data18_34 0 2218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_33 987 2963 (by decide +kernel)) (Block.ok.part holds18_34 0 2218 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_31 3645 305) (Block.add data18_32 (Block.part data18_33 0 987)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 3645 305 (by decide +kernel)) (Block.ok.add holds18_32 (Block.ok.part holds18_33 0 987 (by decide +kernel))))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_30 2439 1511) (Block.part data18_31 0 3645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 2439 1511 (by decide +kernel)) (Block.ok.part holds18_31 0 3645 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_29 1186 2765) (Block.part data18_30 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 1186 2765 (by decide +kernel)) (Block.ok.part holds18_30 0 2439 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_27 3838 112) (Block.add data18_28 (Block.part data18_29 0 1186)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3838 112 (by decide +kernel)) (Block.ok.add holds18_28 (Block.ok.part holds18_29 0 1186 (by decide +kernel))))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_26 2587 1363) (Block.part data18_27 0 3838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2587 1363 (by decide +kernel)) (Block.ok.part holds18_27 0 3838 (by decide +kernel)))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_25 1288 2662) (Block.part data18_26 0 2587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 1288 2662 (by decide +kernel)) (Block.ok.part holds18_26 0 2587 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_24 59 3891) (Block.part data18_25 0 1288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 59 3891 (by decide +kernel)) (Block.ok.part holds18_25 0 1288 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_22 2791 1159) (Block.add data18_23 (Block.part data18_24 0 59)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 2791 1159 (by decide +kernel)) (Block.ok.add holds18_23 (Block.ok.part holds18_24 0 59 (by decide +kernel))))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_21 1441 2509) (Block.part data18_22 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1441 2509 (by decide +kernel)) (Block.ok.part holds18_22 0 2791 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_20 137 3813) (Block.part data18_21 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 137 3813 (by decide +kernel)) (Block.ok.part holds18_21 0 1441 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_18 2673 1277) (Block.add data18_19 (Block.part data18_20 0 137)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 2673 1277 (by decide +kernel)) (Block.ok.add holds18_19 (Block.ok.part holds18_20 0 137 (by decide +kernel))))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_17 1338 2612) (Block.part data18_18 0 2673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1338 2612 (by decide +kernel)) (Block.ok.part holds18_18 0 2673 (by decide +kernel)))
