module

public import PeakReview.Proofs.Edge20S000.Part00027

/-! Terminal root 20. The kernel checks every transition on 167,063 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_14 : Block.ok 20 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_14 3054 948) (Block.part data16_15 0 3395))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 3054 948 (by decide +kernel)) (Block.ok.part holds16_15 0 3395 (by decide +kernel)))

theorem holds15_13 : Block.ok 20 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_13 2644 1358) (Block.part data16_14 0 3054))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 2644 1358 (by decide +kernel)) (Block.ok.part holds16_14 0 3054 (by decide +kernel)))

theorem holds15_12 : Block.ok 20 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_12 2487 1515) (Block.part data16_13 0 2644))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2487 1515 (by decide +kernel)) (Block.ok.part holds16_13 0 2644 (by decide +kernel)))

theorem holds15_11 : Block.ok 20 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_11 2188 1814) (Block.part data16_12 0 2487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 2188 1814 (by decide +kernel)) (Block.ok.part holds16_12 0 2487 (by decide +kernel)))

theorem holds15_10 : Block.ok 20 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_10 1998 2004) (Block.part data16_11 0 2188))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 1998 2004 (by decide +kernel)) (Block.ok.part holds16_11 0 2188 (by decide +kernel)))

theorem holds15_9 : Block.ok 20 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_9 1740 2262) (Block.part data16_10 0 1998))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1740 2262 (by decide +kernel)) (Block.ok.part holds16_10 0 1998 (by decide +kernel)))

theorem holds15_8 : Block.ok 20 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_8 1697 2305) (Block.part data16_9 0 1740))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 1697 2305 (by decide +kernel)) (Block.ok.part holds16_9 0 1740 (by decide +kernel)))

theorem holds15_7 : Block.ok 20 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 1432 2571) (Block.part data16_8 0 1697))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 1432 2571 (by decide +kernel)) (Block.ok.part holds16_8 0 1697 (by decide +kernel)))

theorem holds15_6 : Block.ok 20 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 1114 2888) (Block.part data16_7 0 1432))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 1114 2888 (by decide +kernel)) (Block.ok.part holds16_7 0 1432 (by decide +kernel)))

theorem holds15_5 : Block.ok 20 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 673 3329) (Block.part data16_6 0 1114))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 673 3329 (by decide +kernel)) (Block.ok.part holds16_6 0 1114 (by decide +kernel)))

theorem holds15_4 : Block.ok 20 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 412 3590) (Block.part data16_5 0 673))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 412 3590 (by decide +kernel)) (Block.ok.part holds16_5 0 673 (by decide +kernel)))

theorem holds15_3 : Block.ok 20 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 195 3807) (Block.part data16_4 0 412))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 195 3807 (by decide +kernel)) (Block.ok.part holds16_4 0 412 (by decide +kernel)))

theorem holds15_2 : Block.ok 20 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 87 3915) (Block.part data16_3 0 195))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 87 3915 (by decide +kernel)) (Block.ok.part holds16_3 0 195 (by decide +kernel)))

theorem holds15_1 : Block.ok 20 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 182 3820) (Block.part data16_2 0 87))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 182 3820 (by decide +kernel)) (Block.ok.part holds16_2 0 87 (by decide +kernel)))

theorem holds15_0 : Block.ok 20 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 182))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 182 (by decide +kernel)))

theorem holds14_22 : Block.ok 20 data14_22 :=
  Block.pass (b := (Block.add (Block.part data15_26 2723 1202) data15_27)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 2723 1202 (by decide +kernel)) holds15_27)

theorem holds14_21 : Block.ok 20 data14_21 :=
  Block.pass (b := (Block.add (Block.part data15_25 1595 2330) (Block.part data15_26 0 2723))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 1595 2330 (by decide +kernel)) (Block.ok.part holds15_26 0 2723 (by decide +kernel)))

theorem holds14_20 : Block.ok 20 data14_20 :=
  Block.pass (b := (Block.add (Block.part data15_24 539 3386) (Block.part data15_25 0 1595))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_24 539 3386 (by decide +kernel)) (Block.ok.part holds15_25 0 1595 (by decide +kernel)))

theorem holds14_19 : Block.ok 20 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_22 3437 488) (Block.add data15_23 (Block.part data15_24 0 539)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 3437 488 (by decide +kernel)) (Block.ok.add holds15_23 (Block.ok.part holds15_24 0 539 (by decide +kernel))))

theorem holds14_18 : Block.ok 20 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_21 2373 1552) (Block.part data15_22 0 3437))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 2373 1552 (by decide +kernel)) (Block.ok.part holds15_22 0 3437 (by decide +kernel)))

theorem holds14_17 : Block.ok 20 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_20 1333 2592) (Block.part data15_21 0 2373))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_20 1333 2592 (by decide +kernel)) (Block.ok.part holds15_21 0 2373 (by decide +kernel)))

theorem holds14_16 : Block.ok 20 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_19 613 3312) (Block.part data15_20 0 1333))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 613 3312 (by decide +kernel)) (Block.ok.part holds15_20 0 1333 (by decide +kernel)))

theorem holds14_15 : Block.ok 20 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_17 3797 128) (Block.add data15_18 (Block.part data15_19 0 613)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 3797 128 (by decide +kernel)) (Block.ok.add holds15_18 (Block.ok.part holds15_19 0 613 (by decide +kernel))))

theorem holds14_14 : Block.ok 20 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_16 3127 798) (Block.part data15_17 0 3797))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 3127 798 (by decide +kernel)) (Block.ok.part holds15_17 0 3797 (by decide +kernel)))

theorem holds14_13 : Block.ok 20 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_15 2403 1522) (Block.part data15_16 0 3127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 2403 1522 (by decide +kernel)) (Block.ok.part holds15_16 0 3127 (by decide +kernel)))

theorem holds14_12 : Block.ok 20 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_14 1561 2364) (Block.part data15_15 0 2403))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 1561 2364 (by decide +kernel)) (Block.ok.part holds15_15 0 2403 (by decide +kernel)))

theorem holds14_11 : Block.ok 20 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_13 707 3218) (Block.part data15_14 0 1561))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 707 3218 (by decide +kernel)) (Block.ok.part holds15_14 0 1561 (by decide +kernel)))

theorem holds14_10 : Block.ok 20 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_11 3761 164) (Block.add data15_12 (Block.part data15_13 0 707)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 3761 164 (by decide +kernel)) (Block.ok.add holds15_12 (Block.ok.part holds15_13 0 707 (by decide +kernel))))

theorem holds14_9 : Block.ok 20 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_10 2949 976) (Block.part data15_11 0 3761))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 2949 976 (by decide +kernel)) (Block.ok.part holds15_11 0 3761 (by decide +kernel)))

theorem holds14_8 : Block.ok 20 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_9 2217 1708) (Block.part data15_10 0 2949))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2217 1708 (by decide +kernel)) (Block.ok.part holds15_10 0 2949 (by decide +kernel)))

theorem holds14_7 : Block.ok 20 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_8 1405 2520) (Block.part data15_9 0 2217))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1405 2520 (by decide +kernel)) (Block.ok.part holds15_9 0 2217 (by decide +kernel)))

theorem holds14_6 : Block.ok 20 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_7 755 3170) (Block.part data15_8 0 1405))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 755 3170 (by decide +kernel)) (Block.ok.part holds15_8 0 1405 (by decide +kernel)))

theorem holds14_5 : Block.ok 20 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_5 3729 196) (Block.add data15_6 (Block.part data15_7 0 755)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 3729 196 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 755 (by decide +kernel))))

theorem holds14_4 : Block.ok 20 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_4 2813 1112) (Block.part data15_5 0 3729))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 2813 1112 (by decide +kernel)) (Block.ok.part holds15_5 0 3729 (by decide +kernel)))

theorem holds14_3 : Block.ok 20 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_3 1934 1991) (Block.part data15_4 0 2813))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_3 1934 1991 (by decide +kernel)) (Block.ok.part holds15_4 0 2813 (by decide +kernel)))

theorem holds14_2 : Block.ok 20 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 1293 2632) (Block.part data15_3 0 1934))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 1293 2632 (by decide +kernel)) (Block.ok.part holds15_3 0 1934 (by decide +kernel)))

theorem holds14_1 : Block.ok 20 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 587 3338) (Block.part data15_2 0 1293))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 587 3338 (by decide +kernel)) (Block.ok.part holds15_2 0 1293 (by decide +kernel)))

theorem holds14_0 : Block.ok 20 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 587))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 587 (by decide +kernel)))

theorem holds13_18 : Block.ok 20 data13_18 :=
  Block.pass (b := (Block.add (Block.part data14_21 2926 1092) data14_22)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_21 2926 1092 (by decide +kernel)) holds14_22)

theorem holds13_17 : Block.ok 20 data13_17 :=
  Block.pass (b := (Block.add (Block.part data14_20 1932 2086) (Block.part data14_21 0 2926))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_20 1932 2086 (by decide +kernel)) (Block.ok.part holds14_21 0 2926 (by decide +kernel)))

theorem holds13_16 : Block.ok 20 data13_16 :=
  Block.pass (b := (Block.add (Block.part data14_19 976 3043) (Block.part data14_20 0 1932))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_19 976 3043 (by decide +kernel)) (Block.ok.part holds14_20 0 1932 (by decide +kernel)))

theorem holds13_15 : Block.ok 20 data13_15 :=
  Block.pass (b := (Block.add (Block.part data14_17 3998 20) (Block.add data14_18 (Block.part data14_19 0 976)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 3998 20 (by decide +kernel)) (Block.ok.add holds14_18 (Block.ok.part holds14_19 0 976 (by decide +kernel))))
