module

public import PeakReview.Proofs.Edge16S104S010.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,558 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.part data8_11 285 3338)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_11 285 3338 (by decide +kernel))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_10 929 3040) (Block.part data8_11 0 285))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 929 3040 (by decide +kernel)) (Block.ok.part holds8_11 0 285 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_9 1703 2266) (Block.part data8_10 0 929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1703 2266 (by decide +kernel)) (Block.ok.part holds8_10 0 929 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_8 2323 1646) (Block.part data8_9 0 1703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2323 1646 (by decide +kernel)) (Block.ok.part holds8_9 0 1703 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_7 3008 961) (Block.part data8_8 0 2323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3008 961 (by decide +kernel)) (Block.ok.part holds8_8 0 2323 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_6 3606 363) (Block.part data8_7 0 3008))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3606 363 (by decide +kernel)) (Block.ok.part holds8_7 0 3008 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_6 239 3367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 239 3367 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 781 3187) (Block.part data8_6 0 239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 781 3187 (by decide +kernel)) (Block.ok.part holds8_6 0 239 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 1365 2604) (Block.part data8_5 0 781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1365 2604 (by decide +kernel)) (Block.ok.part holds8_5 0 781 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 2009 1960) (Block.part data8_4 0 1365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2009 1960 (by decide +kernel)) (Block.ok.part holds8_4 0 1365 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2625 1344) (Block.part data8_3 0 2009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2625 1344 (by decide +kernel)) (Block.ok.part holds8_3 0 2009 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 3046 923) (Block.part data8_2 0 2625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3046 923 (by decide +kernel)) (Block.ok.part holds8_2 0 2625 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3404 564) (Block.part data8_1 0 3046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3404 564 (by decide +kernel)) (Block.ok.part holds8_1 0 3046 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3404)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3404 (by decide +kernel))

theorem holds6_32 : Block.ok 16 data6_32 :=
  Block.pass (b := (Block.add (Block.part data7_31 3871 81) data7_32)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 3871 81 (by decide +kernel)) holds7_32)

theorem holds6_31 : Block.ok 16 data6_31 :=
  Block.pass (b := (Block.add (Block.part data7_30 3851 101) (Block.part data7_31 0 3871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_30 3851 101 (by decide +kernel)) (Block.ok.part holds7_31 0 3871 (by decide +kernel)))

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_29 3841 111) (Block.part data7_30 0 3851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_29 3841 111 (by decide +kernel)) (Block.ok.part holds7_30 0 3851 (by decide +kernel)))

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_28 3800 151) (Block.part data7_29 0 3841))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 3800 151 (by decide +kernel)) (Block.ok.part holds7_29 0 3841 (by decide +kernel)))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_27 3748 204) (Block.part data7_28 0 3800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 3748 204 (by decide +kernel)) (Block.ok.part holds7_28 0 3800 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_26 3613 339) (Block.part data7_27 0 3748))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 3613 339 (by decide +kernel)) (Block.ok.part holds7_27 0 3748 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_25 3399 553) (Block.part data7_26 0 3613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 3399 553 (by decide +kernel)) (Block.ok.part holds7_26 0 3613 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_24 3437 514) (Block.part data7_25 0 3399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 3437 514 (by decide +kernel)) (Block.ok.part holds7_25 0 3399 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_23 3359 593) (Block.part data7_24 0 3437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 3359 593 (by decide +kernel)) (Block.ok.part holds7_24 0 3437 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_22 3359 593) (Block.part data7_23 0 3359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 3359 593 (by decide +kernel)) (Block.ok.part holds7_23 0 3359 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_21 3444 508) (Block.part data7_22 0 3359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 3444 508 (by decide +kernel)) (Block.ok.part holds7_22 0 3359 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_20 3495 456) (Block.part data7_21 0 3444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 3495 456 (by decide +kernel)) (Block.ok.part holds7_21 0 3444 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_19 3477 475) (Block.part data7_20 0 3495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 3477 475 (by decide +kernel)) (Block.ok.part holds7_20 0 3495 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_18 3327 625) (Block.part data7_19 0 3477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 3327 625 (by decide +kernel)) (Block.ok.part holds7_19 0 3477 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_17 3122 830) (Block.part data7_18 0 3327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 3122 830 (by decide +kernel)) (Block.ok.part holds7_18 0 3327 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_16 2999 952) (Block.part data7_17 0 3122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 2999 952 (by decide +kernel)) (Block.ok.part holds7_17 0 3122 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_15 2938 1014) (Block.part data7_16 0 2999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2938 1014 (by decide +kernel)) (Block.ok.part holds7_16 0 2999 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_14 2871 1081) (Block.part data7_15 0 2938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2871 1081 (by decide +kernel)) (Block.ok.part holds7_15 0 2938 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_13 2760 1192) (Block.part data7_14 0 2871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2760 1192 (by decide +kernel)) (Block.ok.part holds7_14 0 2871 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_12 2541 1410) (Block.part data7_13 0 2760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 2541 1410 (by decide +kernel)) (Block.ok.part holds7_13 0 2760 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_11 2368 1584) (Block.part data7_12 0 2541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 2368 1584 (by decide +kernel)) (Block.ok.part holds7_12 0 2541 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_10 2367 1585) (Block.part data7_11 0 2368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2367 1585 (by decide +kernel)) (Block.ok.part holds7_11 0 2368 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_9 2413 1539) (Block.part data7_10 0 2367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2413 1539 (by decide +kernel)) (Block.ok.part holds7_10 0 2367 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_8 2476 1475) (Block.part data7_9 0 2413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2476 1475 (by decide +kernel)) (Block.ok.part holds7_9 0 2413 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_7 2715 1237) (Block.part data7_8 0 2476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2715 1237 (by decide +kernel)) (Block.ok.part holds7_8 0 2476 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_6 2729 1223) (Block.part data7_7 0 2715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2729 1223 (by decide +kernel)) (Block.ok.part holds7_7 0 2715 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 2853 1099) (Block.part data7_6 0 2729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2853 1099 (by decide +kernel)) (Block.ok.part holds7_6 0 2729 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 2945 1006) (Block.part data7_5 0 2853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2945 1006 (by decide +kernel)) (Block.ok.part holds7_5 0 2853 (by decide +kernel)))
