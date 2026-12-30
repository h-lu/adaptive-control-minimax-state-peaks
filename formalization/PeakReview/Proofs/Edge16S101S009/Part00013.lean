module

public import PeakReview.Proofs.Edge16S101S009.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,862 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 3745 53) (Block.part data11_2 0 2379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3745 53 (by decide +kernel)) (Block.ok.part holds11_2 0 2379 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 1182 2563)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1182 2563 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2472 1325) (Block.part data11_1 0 1182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2472 1325 (by decide +kernel)) (Block.ok.part holds11_1 0 1182 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2472)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2472 (by decide +kernel))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.part data10_15 2019 1902)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_15 2019 1902 (by decide +kernel))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.add (Block.part data10_14 3641 279) (Block.part data10_15 0 2019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 3641 279 (by decide +kernel)) (Block.ok.part holds10_15 0 2019 (by decide +kernel)))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.part data10_14 1230 2411)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_14 1230 2411 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_13 2609 1311) (Block.part data10_14 0 1230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 2609 1311 (by decide +kernel)) (Block.ok.part holds10_14 0 1230 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_13 9 2600)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_13 9 2600 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_12 1234 2686) (Block.part data10_13 0 9))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 1234 2686 (by decide +kernel)) (Block.ok.part holds10_13 0 9 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_11 2314 1607) (Block.part data10_12 0 1234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 2314 1607 (by decide +kernel)) (Block.ok.part holds10_12 0 1234 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_10 3260 660) (Block.part data10_11 0 2314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 3260 660 (by decide +kernel)) (Block.ok.part holds10_11 0 2314 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.part data10_10 152 3108)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 152 3108 (by decide +kernel))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_9 919 3001) (Block.part data10_10 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 919 3001 (by decide +kernel)) (Block.ok.part holds10_10 0 152 (by decide +kernel)))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_8 1594 2326) (Block.part data10_9 0 919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 1594 2326 (by decide +kernel)) (Block.ok.part holds10_9 0 919 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_7 2333 1588) (Block.part data10_8 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 2333 1588 (by decide +kernel)) (Block.ok.part holds10_8 0 1594 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_6 3173 747) (Block.part data10_7 0 2333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3173 747 (by decide +kernel)) (Block.ok.part holds10_7 0 2333 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.part data10_6 31 3142)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 31 3142 (by decide +kernel))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_5 942 2978) (Block.part data10_6 0 31))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 942 2978 (by decide +kernel)) (Block.ok.part holds10_6 0 31 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_4 1856 2064) (Block.part data10_5 0 942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 1856 2064 (by decide +kernel)) (Block.ok.part holds10_5 0 942 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_3 2782 1139) (Block.part data10_4 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2782 1139 (by decide +kernel)) (Block.ok.part holds10_4 0 1856 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_2 3861 59) (Block.part data10_3 0 2782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3861 59 (by decide +kernel)) (Block.ok.part holds10_3 0 2782 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_2 1041 2820)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1041 2820 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 2076 1844) (Block.part data10_2 0 1041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2076 1844 (by decide +kernel)) (Block.ok.part holds10_2 0 1041 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3011 909) (Block.part data10_1 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3011 909 (by decide +kernel)) (Block.ok.part holds10_1 0 2076 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3011)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3011 (by decide +kernel))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.part data9_21 1167 2827)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_21 1167 2827 (by decide +kernel))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_20 1938 2055) (Block.part data9_21 0 1167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 1938 2055 (by decide +kernel)) (Block.ok.part holds9_21 0 1167 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_19 2590 1403) (Block.part data9_20 0 1938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 2590 1403 (by decide +kernel)) (Block.ok.part holds9_20 0 1938 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_18 3084 910) (Block.part data9_19 0 2590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 3084 910 (by decide +kernel)) (Block.ok.part holds9_19 0 2590 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_17 3625 368) (Block.part data9_18 0 3084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 3625 368 (by decide +kernel)) (Block.ok.part holds9_18 0 3084 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.part data9_17 164 3461)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_17 164 3461 (by decide +kernel))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.add (Block.part data9_16 789 3204) (Block.part data9_17 0 164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 789 3204 (by decide +kernel)) (Block.ok.part holds9_17 0 164 (by decide +kernel)))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_15 1386 2607) (Block.part data9_16 0 789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 1386 2607 (by decide +kernel)) (Block.ok.part holds9_16 0 789 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_14 1875 2119) (Block.part data9_15 0 1386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 1875 2119 (by decide +kernel)) (Block.ok.part holds9_15 0 1386 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_13 2485 1508) (Block.part data9_14 0 1875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 2485 1508 (by decide +kernel)) (Block.ok.part holds9_14 0 1875 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_12 2794 1199) (Block.part data9_13 0 2485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2794 1199 (by decide +kernel)) (Block.ok.part holds9_13 0 2485 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_11 3072 921) (Block.part data9_12 0 2794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3072 921 (by decide +kernel)) (Block.ok.part holds9_12 0 2794 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_10 3316 678) (Block.part data9_11 0 3072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3316 678 (by decide +kernel)) (Block.ok.part holds9_11 0 3072 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_9 3628 365) (Block.part data9_10 0 3316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3628 365 (by decide +kernel)) (Block.ok.part holds9_10 0 3316 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_8 3910 83) (Block.part data9_9 0 3628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3910 83 (by decide +kernel)) (Block.ok.part holds9_9 0 3628 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.part data9_8 308 3602)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 308 3602 (by decide +kernel))
