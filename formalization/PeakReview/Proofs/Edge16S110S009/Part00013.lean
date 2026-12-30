module

public import PeakReview.Proofs.Edge16S110S009.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,796 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_27 : Block.ok 16 data9_27 :=
  Block.pass (b := (Block.part data10_16 1648 2256)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_16 1648 2256 (by decide +kernel))

theorem holds9_26 : Block.ok 16 data9_26 :=
  Block.pass (b := (Block.add (Block.part data10_15 3118 786) (Block.part data10_16 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 3118 786 (by decide +kernel)) (Block.ok.part holds10_16 0 1648 (by decide +kernel)))

theorem holds9_25 : Block.ok 16 data9_25 :=
  Block.pass (b := (Block.part data10_15 617 2501)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_15 617 2501 (by decide +kernel))

theorem holds9_24 : Block.ok 16 data9_24 :=
  Block.pass (b := (Block.add (Block.part data10_14 1916 1988) (Block.part data10_15 0 617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 1916 1988 (by decide +kernel)) (Block.ok.part holds10_15 0 617 (by decide +kernel)))

theorem holds9_23 : Block.ok 16 data9_23 :=
  Block.pass (b := (Block.add (Block.part data10_13 3313 591) (Block.part data10_14 0 1916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 3313 591 (by decide +kernel)) (Block.ok.part holds10_14 0 1916 (by decide +kernel)))

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.part data10_13 832 2481)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_13 832 2481 (by decide +kernel))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.add (Block.part data10_12 2267 1636) (Block.part data10_13 0 832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 2267 1636 (by decide +kernel)) (Block.ok.part holds10_13 0 832 (by decide +kernel)))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.add (Block.part data10_11 3711 193) (Block.part data10_12 0 2267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 3711 193 (by decide +kernel)) (Block.ok.part holds10_12 0 2267 (by decide +kernel)))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.part data10_11 1203 2508)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 1203 2508 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_10 2596 1308) (Block.part data10_11 0 1203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2596 1308 (by decide +kernel)) (Block.ok.part holds10_11 0 1203 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_9 3800 104) (Block.part data10_10 0 2596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 3800 104 (by decide +kernel)) (Block.ok.part holds10_10 0 2596 (by decide +kernel)))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.part data10_9 1031 2769)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 1031 2769 (by decide +kernel))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_8 2344 1559) (Block.part data10_9 0 1031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 2344 1559 (by decide +kernel)) (Block.ok.part holds10_9 0 1031 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_7 3822 82) (Block.part data10_8 0 2344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3822 82 (by decide +kernel)) (Block.ok.part holds10_8 0 2344 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.part data10_7 1515 2307)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 1515 2307 (by decide +kernel))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_6 2989 915) (Block.part data10_7 0 1515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2989 915 (by decide +kernel)) (Block.ok.part holds10_7 0 1515 (by decide +kernel)))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.part data10_6 563 2426)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 563 2426 (by decide +kernel))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_5 2191 1713) (Block.part data10_6 0 563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2191 1713 (by decide +kernel)) (Block.ok.part holds10_6 0 563 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_4 3779 124) (Block.part data10_5 0 2191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3779 124 (by decide +kernel)) (Block.ok.part holds10_5 0 2191 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_4 1485 2294)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 1485 2294 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_3 3161 743) (Block.part data10_4 0 1485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3161 743 (by decide +kernel)) (Block.ok.part holds10_4 0 1485 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_3 1066 2095)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 1066 2095 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 2990 914) (Block.part data10_3 0 1066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2990 914 (by decide +kernel)) (Block.ok.part holds10_3 0 1066 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_2 865 2125)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 865 2125 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 2455 1449) (Block.part data10_2 0 865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2455 1449 (by decide +kernel)) (Block.ok.part holds10_2 0 865 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 298 2157)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 298 2157 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2184 1719) (Block.part data10_1 0 298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2184 1719 (by decide +kernel)) (Block.ok.part holds10_1 0 298 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2184)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2184 (by decide +kernel))

theorem holds8_35 : Block.ok 16 data8_35 :=
  Block.pass (b := (Block.part data9_27 883 3007)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_27 883 3007 (by decide +kernel))

theorem holds8_34 : Block.ok 16 data8_34 :=
  Block.pass (b := (Block.add (Block.part data9_26 1819 2071) (Block.part data9_27 0 883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_26 1819 2071 (by decide +kernel)) (Block.ok.part holds9_27 0 883 (by decide +kernel)))

theorem holds8_33 : Block.ok 16 data8_33 :=
  Block.pass (b := (Block.add (Block.part data9_25 2686 1204) (Block.part data9_26 0 1819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_25 2686 1204 (by decide +kernel)) (Block.ok.part holds9_26 0 1819 (by decide +kernel)))

theorem holds8_32 : Block.ok 16 data8_32 :=
  Block.pass (b := (Block.add (Block.part data9_24 3453 436) (Block.part data9_25 0 2686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_24 3453 436 (by decide +kernel)) (Block.ok.part holds9_25 0 2686 (by decide +kernel)))

theorem holds8_31 : Block.ok 16 data8_31 :=
  Block.pass (b := (Block.part data9_24 387 3066)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_24 387 3066 (by decide +kernel))

theorem holds8_30 : Block.ok 16 data8_30 :=
  Block.pass (b := (Block.add (Block.part data9_23 1359 2531) (Block.part data9_24 0 387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_23 1359 2531 (by decide +kernel)) (Block.ok.part holds9_24 0 387 (by decide +kernel)))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.add (Block.part data9_22 2333 1557) (Block.part data9_23 0 1359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_22 2333 1557 (by decide +kernel)) (Block.ok.part holds9_23 0 1359 (by decide +kernel)))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.add (Block.part data9_21 3174 715) (Block.part data9_22 0 2333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 3174 715 (by decide +kernel)) (Block.ok.part holds9_22 0 2333 (by decide +kernel)))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.part data9_21 223 2951)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_21 223 2951 (by decide +kernel))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_20 1145 2745) (Block.part data9_21 0 223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 1145 2745 (by decide +kernel)) (Block.ok.part holds9_21 0 223 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.add (Block.part data9_19 1982 1908) (Block.part data9_20 0 1145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 1982 1908 (by decide +kernel)) (Block.ok.part holds9_20 0 1145 (by decide +kernel)))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_18 2777 1112) (Block.part data9_19 0 1982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 2777 1112 (by decide +kernel)) (Block.ok.part holds9_19 0 1982 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_17 3540 350) (Block.part data9_18 0 2777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 3540 350 (by decide +kernel)) (Block.ok.part holds9_18 0 2777 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.part data9_17 342 3198)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_17 342 3198 (by decide +kernel))
