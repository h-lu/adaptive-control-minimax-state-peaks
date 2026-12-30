module

public import PeakReview.Proofs.Edge16S104S014.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,198 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2544 1385) (Block.part data8_3 0 2227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2544 1385 (by decide +kernel)) (Block.ok.part holds8_3 0 2227 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2943 987) (Block.part data8_2 0 2544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2943 987 (by decide +kernel)) (Block.ok.part holds8_2 0 2544 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3384 545) (Block.part data8_1 0 2943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3384 545 (by decide +kernel)) (Block.ok.part holds8_1 0 2943 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3384)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3384 (by decide +kernel))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_28 3251 708) data7_29)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 3251 708 (by decide +kernel)) holds7_29)

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_27 2672 1287) (Block.part data7_28 0 3251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 2672 1287 (by decide +kernel)) (Block.ok.part holds7_28 0 3251 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_26 2097 1862) (Block.part data7_27 0 2672))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 2097 1862 (by decide +kernel)) (Block.ok.part holds7_27 0 2672 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_25 1543 2416) (Block.part data7_26 0 2097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 1543 2416 (by decide +kernel)) (Block.ok.part holds7_26 0 2097 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_24 793 3166) (Block.part data7_25 0 1543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 793 3166 (by decide +kernel)) (Block.ok.part holds7_25 0 1543 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_23 263 3696) (Block.part data7_24 0 793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 263 3696 (by decide +kernel)) (Block.ok.part holds7_24 0 793 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_21 3700 259) (Block.add data7_22 (Block.part data7_23 0 263)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 3700 259 (by decide +kernel)) (Block.ok.add holds7_22 (Block.ok.part holds7_23 0 263 (by decide +kernel))))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_20 3128 831) (Block.part data7_21 0 3700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 3128 831 (by decide +kernel)) (Block.ok.part holds7_21 0 3700 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_19 2479 1480) (Block.part data7_20 0 3128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 2479 1480 (by decide +kernel)) (Block.ok.part holds7_20 0 3128 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_18 2098 1861) (Block.part data7_19 0 2479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 2098 1861 (by decide +kernel)) (Block.ok.part holds7_19 0 2479 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_17 1827 2132) (Block.part data7_18 0 2098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 1827 2132 (by decide +kernel)) (Block.ok.part holds7_18 0 2098 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_16 1483 2476) (Block.part data7_17 0 1827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1483 2476 (by decide +kernel)) (Block.ok.part holds7_17 0 1827 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_15 1237 2722) (Block.part data7_16 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 1237 2722 (by decide +kernel)) (Block.ok.part holds7_16 0 1483 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_14 1054 2905) (Block.part data7_15 0 1237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 1054 2905 (by decide +kernel)) (Block.ok.part holds7_15 0 1237 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_13 867 3092) (Block.part data7_14 0 1054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 867 3092 (by decide +kernel)) (Block.ok.part holds7_14 0 1054 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_12 642 3317) (Block.part data7_13 0 867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 642 3317 (by decide +kernel)) (Block.ok.part holds7_13 0 867 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_11 292 3667) (Block.part data7_12 0 642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 292 3667 (by decide +kernel)) (Block.ok.part holds7_12 0 642 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_9 3810 149) (Block.add data7_10 (Block.part data7_11 0 292)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 3810 149 (by decide +kernel)) (Block.ok.add holds7_10 (Block.ok.part holds7_11 0 292 (by decide +kernel))))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_8 3366 593) (Block.part data7_9 0 3810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3366 593 (by decide +kernel)) (Block.ok.part holds7_9 0 3810 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_7 2938 1021) (Block.part data7_8 0 3366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 2938 1021 (by decide +kernel)) (Block.ok.part holds7_8 0 3366 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_6 2455 1504) (Block.part data7_7 0 2938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2455 1504 (by decide +kernel)) (Block.ok.part holds7_7 0 2938 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 1986 1973) (Block.part data7_6 0 2455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 1986 1973 (by decide +kernel)) (Block.ok.part holds7_6 0 2455 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 1433 2526) (Block.part data7_5 0 1986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1433 2526 (by decide +kernel)) (Block.ok.part holds7_5 0 1986 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 1007 2952) (Block.part data7_4 0 1433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1007 2952 (by decide +kernel)) (Block.ok.part holds7_4 0 1433 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 588 3371) (Block.part data7_3 0 1007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 588 3371 (by decide +kernel)) (Block.ok.part holds7_3 0 1007 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 318 3641) (Block.part data7_2 0 588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 318 3641 (by decide +kernel)) (Block.ok.part holds7_2 0 588 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 318 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_25 2888 1109) data6_26)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 2888 1109 (by decide +kernel)) holds6_26)

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_24 1898 2099) (Block.part data6_25 0 2888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 1898 2099 (by decide +kernel)) (Block.ok.part holds6_25 0 2888 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_23 827 3170) (Block.part data6_24 0 1898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 827 3170 (by decide +kernel)) (Block.ok.part holds6_24 0 1898 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_21 3780 217) (Block.add data6_22 (Block.part data6_23 0 827)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 3780 217 (by decide +kernel)) (Block.ok.add holds6_22 (Block.ok.part holds6_23 0 827 (by decide +kernel))))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_20 2877 1120) (Block.part data6_21 0 3780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 2877 1120 (by decide +kernel)) (Block.ok.part holds6_21 0 3780 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_19 1947 2050) (Block.part data6_20 0 2877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 1947 2050 (by decide +kernel)) (Block.ok.part holds6_20 0 2877 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_18 903 3094) (Block.part data6_19 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 903 3094 (by decide +kernel)) (Block.ok.part holds6_19 0 1947 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 3969 28) (Block.add data6_17 (Block.part data6_18 0 903)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 3969 28 (by decide +kernel)) (Block.ok.add holds6_17 (Block.ok.part holds6_18 0 903 (by decide +kernel))))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_15 3110 887) (Block.part data6_16 0 3969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 3110 887 (by decide +kernel)) (Block.ok.part holds6_16 0 3969 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_14 2165 1832) (Block.part data6_15 0 3110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 2165 1832 (by decide +kernel)) (Block.ok.part holds6_15 0 3110 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_13 1353 2644) (Block.part data6_14 0 2165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 1353 2644 (by decide +kernel)) (Block.ok.part holds6_14 0 2165 (by decide +kernel)))
