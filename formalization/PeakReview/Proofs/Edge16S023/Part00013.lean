module

public import PeakReview.Proofs.Edge16S023.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,659 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S002.data0_2 1628 2166) (Block.part Edge16S023S002.data0_3 0 2412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S002.holds0_2 1628 2166 (by decide +kernel)) (Block.ok.part Edge16S023S002.holds0_3 0 2412 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S002.data0_1 1020 2774) (Block.part Edge16S023S002.data0_2 0 1628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S002.holds0_1 1020 2774 (by decide +kernel)) (Block.ok.part Edge16S023S002.holds0_2 0 1628 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S002.data0_0 386 3408) (Block.part Edge16S023S002.data0_1 0 1020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S002.holds0_0 386 3408 (by decide +kernel)) (Block.ok.part Edge16S023S002.holds0_1 0 1020 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S001.data0_11 3503 291) (Block.add Edge16S023S001.data0_12 (Block.part Edge16S023S002.data0_0 0 386)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S001.holds0_11 3503 291 (by decide +kernel)) (Block.ok.add Edge16S023S001.holds0_12 (Block.ok.part Edge16S023S002.holds0_0 0 386 (by decide +kernel))))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S001.data0_10 2739 1055) (Block.part Edge16S023S001.data0_11 0 3503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S001.holds0_10 2739 1055 (by decide +kernel)) (Block.ok.part Edge16S023S001.holds0_11 0 3503 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S001.data0_9 1948 1846) (Block.part Edge16S023S001.data0_10 0 2739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S001.holds0_9 1948 1846 (by decide +kernel)) (Block.ok.part Edge16S023S001.holds0_10 0 2739 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S001.data0_8 1217 2577) (Block.part Edge16S023S001.data0_9 0 1948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S001.holds0_8 1217 2577 (by decide +kernel)) (Block.ok.part Edge16S023S001.holds0_9 0 1948 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S001.data0_7 607 3187) (Block.part Edge16S023S001.data0_8 0 1217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S001.holds0_7 607 3187 (by decide +kernel)) (Block.ok.part Edge16S023S001.holds0_8 0 1217 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S001.data0_6 153 3641) (Block.part Edge16S023S001.data0_7 0 607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S001.holds0_6 153 3641 (by decide +kernel)) (Block.ok.part Edge16S023S001.holds0_7 0 607 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S001.data0_4 3456 338) (Block.add Edge16S023S001.data0_5 (Block.part Edge16S023S001.data0_6 0 153)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S001.holds0_4 3456 338 (by decide +kernel)) (Block.ok.add Edge16S023S001.holds0_5 (Block.ok.part Edge16S023S001.holds0_6 0 153 (by decide +kernel))))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S001.data0_3 2908 886) (Block.part Edge16S023S001.data0_4 0 3456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S001.holds0_3 2908 886 (by decide +kernel)) (Block.ok.part Edge16S023S001.holds0_4 0 3456 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S001.data0_2 2424 1370) (Block.part Edge16S023S001.data0_3 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S001.holds0_2 2424 1370 (by decide +kernel)) (Block.ok.part Edge16S023S001.holds0_3 0 2908 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S001.data0_1 2109 1685) (Block.part Edge16S023S001.data0_2 0 2424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S001.holds0_1 2109 1685 (by decide +kernel)) (Block.ok.part Edge16S023S001.holds0_2 0 2424 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S001.data0_0 1850 1944) (Block.part Edge16S023S001.data0_1 0 2109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S001.holds0_0 1850 1944 (by decide +kernel)) (Block.ok.part Edge16S023S001.holds0_1 0 2109 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S000.data0_12 1501 2293) (Block.part Edge16S023S001.data0_0 0 1850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S000.holds0_12 1501 2293 (by decide +kernel)) (Block.ok.part Edge16S023S001.holds0_0 0 1850 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S000.data0_11 1193 2601) (Block.part Edge16S023S000.data0_12 0 1501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S000.holds0_11 1193 2601 (by decide +kernel)) (Block.ok.part Edge16S023S000.holds0_12 0 1501 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S000.data0_10 834 2960) (Block.part Edge16S023S000.data0_11 0 1193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S000.holds0_10 834 2960 (by decide +kernel)) (Block.ok.part Edge16S023S000.holds0_11 0 1193 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S000.data0_9 316 3478) (Block.part Edge16S023S000.data0_10 0 834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S000.holds0_9 316 3478 (by decide +kernel)) (Block.ok.part Edge16S023S000.holds0_10 0 834 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S000.data0_8 78 3716) (Block.part Edge16S023S000.data0_9 0 316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S000.holds0_8 78 3716 (by decide +kernel)) (Block.ok.part Edge16S023S000.holds0_9 0 316 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S000.data0_6 3507 287) (Block.add Edge16S023S000.data0_7 (Block.part Edge16S023S000.data0_8 0 78)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S000.holds0_6 3507 287 (by decide +kernel)) (Block.ok.add Edge16S023S000.holds0_7 (Block.ok.part Edge16S023S000.holds0_8 0 78 (by decide +kernel))))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S000.data0_5 3123 671) (Block.part Edge16S023S000.data0_6 0 3507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S000.holds0_5 3123 671 (by decide +kernel)) (Block.ok.part Edge16S023S000.holds0_6 0 3507 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S000.data0_4 2596 1198) (Block.part Edge16S023S000.data0_5 0 3123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S000.holds0_4 2596 1198 (by decide +kernel)) (Block.ok.part Edge16S023S000.holds0_5 0 3123 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S000.data0_3 2064 1730) (Block.part Edge16S023S000.data0_4 0 2596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S000.holds0_3 2064 1730 (by decide +kernel)) (Block.ok.part Edge16S023S000.holds0_4 0 2596 (by decide +kernel)))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S000.data0_2 1347 2447) (Block.part Edge16S023S000.data0_3 0 2064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S000.holds0_2 1347 2447 (by decide +kernel)) (Block.ok.part Edge16S023S000.holds0_3 0 2064 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S023S000.data0_1 703 3091) (Block.part Edge16S023S000.data0_2 0 1347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S023S000.holds0_1 703 3091 (by decide +kernel)) (Block.ok.part Edge16S023S000.holds0_2 0 1347 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.add Edge16S023S000.data0_0 (Block.part Edge16S023S000.data0_1 0 703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add Edge16S023S000.holds0_0 (Block.ok.part Edge16S023S000.holds0_1 0 703 (by decide +kernel)))

theorem holds22_68 : Block.ok 16 data22_68 :=
  Block.pass (b := (Block.part data23_67 843 3173)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_67 843 3173 (by decide +kernel))

theorem holds22_67 : Block.ok 16 data22_67 :=
  Block.pass (b := (Block.add (Block.part data23_66 1462 2554) (Block.part data23_67 0 843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_66 1462 2554 (by decide +kernel)) (Block.ok.part holds23_67 0 843 (by decide +kernel)))

theorem holds22_66 : Block.ok 16 data22_66 :=
  Block.pass (b := (Block.add (Block.part data23_65 1982 2034) (Block.part data23_66 0 1462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_65 1982 2034 (by decide +kernel)) (Block.ok.part holds23_66 0 1462 (by decide +kernel)))

theorem holds22_65 : Block.ok 16 data22_65 :=
  Block.pass (b := (Block.add (Block.part data23_64 2438 1578) (Block.part data23_65 0 1982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_64 2438 1578 (by decide +kernel)) (Block.ok.part holds23_65 0 1982 (by decide +kernel)))

theorem holds22_64 : Block.ok 16 data22_64 :=
  Block.pass (b := (Block.add (Block.part data23_63 2813 1203) (Block.part data23_64 0 2438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_63 2813 1203 (by decide +kernel)) (Block.ok.part holds23_64 0 2438 (by decide +kernel)))

theorem holds22_63 : Block.ok 16 data22_63 :=
  Block.pass (b := (Block.add (Block.part data23_62 3239 777) (Block.part data23_63 0 2813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_62 3239 777 (by decide +kernel)) (Block.ok.part holds23_63 0 2813 (by decide +kernel)))

theorem holds22_62 : Block.ok 16 data22_62 :=
  Block.pass (b := (Block.add (Block.part data23_61 3606 409) (Block.part data23_62 0 3239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_61 3606 409 (by decide +kernel)) (Block.ok.part holds23_62 0 3239 (by decide +kernel)))

theorem holds22_61 : Block.ok 16 data22_61 :=
  Block.pass (b := (Block.part data23_61 3 3603)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_61 3 3603 (by decide +kernel))

theorem holds22_60 : Block.ok 16 data22_60 :=
  Block.pass (b := (Block.add (Block.part data23_60 297 3719) (Block.part data23_61 0 3))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_60 297 3719 (by decide +kernel)) (Block.ok.part holds23_61 0 3 (by decide +kernel)))

theorem holds22_59 : Block.ok 16 data22_59 :=
  Block.pass (b := (Block.add (Block.part data23_59 682 3334) (Block.part data23_60 0 297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_59 682 3334 (by decide +kernel)) (Block.ok.part holds23_60 0 297 (by decide +kernel)))

theorem holds22_58 : Block.ok 16 data22_58 :=
  Block.pass (b := (Block.add (Block.part data23_58 1145 2871) (Block.part data23_59 0 682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_58 1145 2871 (by decide +kernel)) (Block.ok.part holds23_59 0 682 (by decide +kernel)))

theorem holds22_57 : Block.ok 16 data22_57 :=
  Block.pass (b := (Block.add (Block.part data23_57 1522 2494) (Block.part data23_58 0 1145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_57 1522 2494 (by decide +kernel)) (Block.ok.part holds23_58 0 1145 (by decide +kernel)))

theorem holds22_56 : Block.ok 16 data22_56 :=
  Block.pass (b := (Block.add (Block.part data23_56 1755 2261) (Block.part data23_57 0 1522))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_56 1755 2261 (by decide +kernel)) (Block.ok.part holds23_57 0 1522 (by decide +kernel)))

theorem holds22_55 : Block.ok 16 data22_55 :=
  Block.pass (b := (Block.add (Block.part data23_55 1935 2081) (Block.part data23_56 0 1755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_55 1935 2081 (by decide +kernel)) (Block.ok.part holds23_56 0 1755 (by decide +kernel)))

theorem holds22_54 : Block.ok 16 data22_54 :=
  Block.pass (b := (Block.add (Block.part data23_54 2252 1763) (Block.part data23_55 0 1935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_54 2252 1763 (by decide +kernel)) (Block.ok.part holds23_55 0 1935 (by decide +kernel)))

theorem holds22_53 : Block.ok 16 data22_53 :=
  Block.pass (b := (Block.add (Block.part data23_53 2405 1611) (Block.part data23_54 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_53 2405 1611 (by decide +kernel)) (Block.ok.part holds23_54 0 2252 (by decide +kernel)))
