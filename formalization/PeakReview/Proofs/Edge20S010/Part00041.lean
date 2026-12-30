module

public import PeakReview.Proofs.Edge20S010.Part00034

/-! Terminal root 20. The kernel checks every transition on 167,705 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_21 : Block.ok 20 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_21 1328 2601) (Block.part data18_22 0 1246))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 1328 2601 (by decide +kernel)) (Block.ok.part holds18_22 0 1246 (by decide +kernel)))

theorem holds17_20 : Block.ok 20 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_20 1387 2542) (Block.part data18_21 0 1328))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1387 2542 (by decide +kernel)) (Block.ok.part holds18_21 0 1328 (by decide +kernel)))

theorem holds17_19 : Block.ok 20 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_19 1379 2550) (Block.part data18_20 0 1387))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1379 2550 (by decide +kernel)) (Block.ok.part holds18_20 0 1387 (by decide +kernel)))

theorem holds17_18 : Block.ok 20 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_18 1249 2680) (Block.part data18_19 0 1379))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 1249 2680 (by decide +kernel)) (Block.ok.part holds18_19 0 1379 (by decide +kernel)))

theorem holds17_17 : Block.ok 20 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_17 1235 2695) (Block.part data18_18 0 1249))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 1235 2695 (by decide +kernel)) (Block.ok.part holds18_18 0 1249 (by decide +kernel)))

theorem holds17_16 : Block.ok 20 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_16 1259 2670) (Block.part data18_17 0 1235))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 1259 2670 (by decide +kernel)) (Block.ok.part holds18_17 0 1235 (by decide +kernel)))

theorem holds17_15 : Block.ok 20 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_15 1389 2540) (Block.part data18_16 0 1259))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1389 2540 (by decide +kernel)) (Block.ok.part holds18_16 0 1259 (by decide +kernel)))

theorem holds17_14 : Block.ok 20 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_14 1367 2562) (Block.part data18_15 0 1389))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 1367 2562 (by decide +kernel)) (Block.ok.part holds18_15 0 1389 (by decide +kernel)))

theorem holds17_13 : Block.ok 20 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_13 1543 2386) (Block.part data18_14 0 1367))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 1543 2386 (by decide +kernel)) (Block.ok.part holds18_14 0 1367 (by decide +kernel)))

theorem holds17_12 : Block.ok 20 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_12 1845 2084) (Block.part data18_13 0 1543))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 1845 2084 (by decide +kernel)) (Block.ok.part holds18_13 0 1543 (by decide +kernel)))

theorem holds17_11 : Block.ok 20 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 2145 1785) (Block.part data18_12 0 1845))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2145 1785 (by decide +kernel)) (Block.ok.part holds18_12 0 1845 (by decide +kernel)))

theorem holds17_10 : Block.ok 20 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 2387 1542) (Block.part data18_11 0 2145))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2387 1542 (by decide +kernel)) (Block.ok.part holds18_11 0 2145 (by decide +kernel)))

theorem holds17_9 : Block.ok 20 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 2632 1297) (Block.part data18_10 0 2387))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2632 1297 (by decide +kernel)) (Block.ok.part holds18_10 0 2387 (by decide +kernel)))

theorem holds17_8 : Block.ok 20 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 2837 1092) (Block.part data18_9 0 2632))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 2837 1092 (by decide +kernel)) (Block.ok.part holds18_9 0 2632 (by decide +kernel)))

theorem holds17_7 : Block.ok 20 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 2997 932) (Block.part data18_8 0 2837))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2997 932 (by decide +kernel)) (Block.ok.part holds18_8 0 2837 (by decide +kernel)))

theorem holds17_6 : Block.ok 20 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 3022 907) (Block.part data18_7 0 2997))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 3022 907 (by decide +kernel)) (Block.ok.part holds18_7 0 2997 (by decide +kernel)))

theorem holds17_5 : Block.ok 20 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 2758 1172) (Block.part data18_6 0 3022))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 2758 1172 (by decide +kernel)) (Block.ok.part holds18_6 0 3022 (by decide +kernel)))

theorem holds17_4 : Block.ok 20 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 2359 1570) (Block.part data18_5 0 2758))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2359 1570 (by decide +kernel)) (Block.ok.part holds18_5 0 2758 (by decide +kernel)))

theorem holds17_3 : Block.ok 20 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 1738 2191) (Block.part data18_4 0 2359))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 1738 2191 (by decide +kernel)) (Block.ok.part holds18_4 0 2359 (by decide +kernel)))

theorem holds17_2 : Block.ok 20 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1159 2770) (Block.part data18_3 0 1738))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1159 2770 (by decide +kernel)) (Block.ok.part holds18_3 0 1738 (by decide +kernel)))

theorem holds17_1 : Block.ok 20 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 540 3389) (Block.part data18_2 0 1159))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 540 3389 (by decide +kernel)) (Block.ok.part holds18_2 0 1159 (by decide +kernel)))

theorem holds17_0 : Block.ok 20 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 540))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 540 (by decide +kernel)))

theorem holds16_31 : Block.ok 20 data16_31 :=
  Block.pass (b := (Block.add (Block.part data17_33 3603 395) data17_34)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 3603 395 (by decide +kernel)) holds17_34)

theorem holds16_30 : Block.ok 20 data16_30 :=
  Block.pass (b := (Block.add (Block.part data17_32 3184 815) (Block.part data17_33 0 3603))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 3184 815 (by decide +kernel)) (Block.ok.part holds17_33 0 3603 (by decide +kernel)))

theorem holds16_29 : Block.ok 20 data16_29 :=
  Block.pass (b := (Block.add (Block.part data17_31 2802 1196) (Block.part data17_32 0 3184))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 2802 1196 (by decide +kernel)) (Block.ok.part holds17_32 0 3184 (by decide +kernel)))

theorem holds16_28 : Block.ok 20 data16_28 :=
  Block.pass (b := (Block.add (Block.part data17_30 2365 1634) (Block.part data17_31 0 2802))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 2365 1634 (by decide +kernel)) (Block.ok.part holds17_31 0 2802 (by decide +kernel)))

theorem holds16_27 : Block.ok 20 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_29 1978 2020) (Block.part data17_30 0 2365))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 1978 2020 (by decide +kernel)) (Block.ok.part holds17_30 0 2365 (by decide +kernel)))

theorem holds16_26 : Block.ok 20 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_28 1652 2347) (Block.part data17_29 0 1978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 1652 2347 (by decide +kernel)) (Block.ok.part holds17_29 0 1978 (by decide +kernel)))

theorem holds16_25 : Block.ok 20 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_27 1245 2753) (Block.part data17_28 0 1652))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 1245 2753 (by decide +kernel)) (Block.ok.part holds17_28 0 1652 (by decide +kernel)))

theorem holds16_24 : Block.ok 20 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_26 798 3201) (Block.part data17_27 0 1245))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 798 3201 (by decide +kernel)) (Block.ok.part holds17_27 0 1245 (by decide +kernel)))

theorem holds16_23 : Block.ok 20 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_25 382 3616) (Block.part data17_26 0 798))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 382 3616 (by decide +kernel)) (Block.ok.part holds17_26 0 798 (by decide +kernel)))

theorem holds16_22 : Block.ok 20 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_23 3970 28) (Block.add data17_24 (Block.part data17_25 0 382)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3970 28 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 382 (by decide +kernel))))

theorem holds16_21 : Block.ok 20 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_22 3484 515) (Block.part data17_23 0 3970))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 3484 515 (by decide +kernel)) (Block.ok.part holds17_23 0 3970 (by decide +kernel)))

theorem holds16_20 : Block.ok 20 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_21 3074 924) (Block.part data17_22 0 3484))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 3074 924 (by decide +kernel)) (Block.ok.part holds17_22 0 3484 (by decide +kernel)))

theorem holds16_19 : Block.ok 20 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_20 2784 1215) (Block.part data17_21 0 3074))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 2784 1215 (by decide +kernel)) (Block.ok.part holds17_21 0 3074 (by decide +kernel)))

theorem holds16_18 : Block.ok 20 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_19 2481 1517) (Block.part data17_20 0 2784))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 2481 1517 (by decide +kernel)) (Block.ok.part holds17_20 0 2784 (by decide +kernel)))

theorem holds16_17 : Block.ok 20 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_18 2088 1911) (Block.part data17_19 0 2481))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 2088 1911 (by decide +kernel)) (Block.ok.part holds17_19 0 2481 (by decide +kernel)))

theorem holds16_16 : Block.ok 20 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_17 1616 2382) (Block.part data17_18 0 2088))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 1616 2382 (by decide +kernel)) (Block.ok.part holds17_18 0 2088 (by decide +kernel)))

theorem holds16_15 : Block.ok 20 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_16 1171 2828) (Block.part data17_17 0 1616))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 1171 2828 (by decide +kernel)) (Block.ok.part holds17_17 0 1616 (by decide +kernel)))

theorem holds16_14 : Block.ok 20 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_15 812 3186) (Block.part data17_16 0 1171))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 812 3186 (by decide +kernel)) (Block.ok.part holds17_16 0 1171 (by decide +kernel)))

theorem holds16_13 : Block.ok 20 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_14 410 3589) (Block.part data17_15 0 812))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 410 3589 (by decide +kernel)) (Block.ok.part holds17_15 0 812 (by decide +kernel)))

theorem holds16_12 : Block.ok 20 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_13 140 3858) (Block.part data17_14 0 410))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 140 3858 (by decide +kernel)) (Block.ok.part holds17_14 0 410 (by decide +kernel)))
