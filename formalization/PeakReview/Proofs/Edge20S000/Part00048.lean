module

public import PeakReview.Proofs.Edge20S000.Part00041

/-! Terminal root 20. The kernel checks every transition on 163,811 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 912 3044) (Block.part data12_4 0 1068))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 912 3044 (by decide +kernel)) (Block.ok.part holds12_4 0 1068 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 640 3317) (Block.part data12_3 0 912))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 640 3317 (by decide +kernel)) (Block.ok.part holds12_3 0 912 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 303 3654) (Block.part data12_2 0 640))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 303 3654 (by decide +kernel)) (Block.ok.part holds12_2 0 640 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 303))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 303 (by decide +kernel)))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.part data11_14 487 3500)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_14 487 3500 (by decide +kernel))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_13 1010 2977) (Block.part data11_14 0 487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 1010 2977 (by decide +kernel)) (Block.ok.part holds11_14 0 487 (by decide +kernel)))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_12 1384 2602) (Block.part data11_13 0 1010))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 1384 2602 (by decide +kernel)) (Block.ok.part holds11_13 0 1010 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_11 1850 2137) (Block.part data11_12 0 1384))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 1850 2137 (by decide +kernel)) (Block.ok.part holds11_12 0 1384 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_10 2493 1494) (Block.part data11_11 0 1850))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 2493 1494 (by decide +kernel)) (Block.ok.part holds11_11 0 1850 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_9 3258 728) (Block.part data11_10 0 2493))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 3258 728 (by decide +kernel)) (Block.ok.part holds11_10 0 2493 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_8 3767 220) (Block.part data11_9 0 3258))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3767 220 (by decide +kernel)) (Block.ok.part holds11_9 0 3258 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.part data11_8 114 3653)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_8 114 3653 (by decide +kernel))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_7 549 3438) (Block.part data11_8 0 114))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 549 3438 (by decide +kernel)) (Block.ok.part holds11_8 0 114 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 1204 2782) (Block.part data11_7 0 549))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 1204 2782 (by decide +kernel)) (Block.ok.part holds11_7 0 549 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 1865 2122) (Block.part data11_6 0 1204))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 1865 2122 (by decide +kernel)) (Block.ok.part holds11_6 0 1204 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 2461 1526) (Block.part data11_5 0 1865))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2461 1526 (by decide +kernel)) (Block.ok.part holds11_5 0 1865 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 2915 1071) (Block.part data11_4 0 2461))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2915 1071 (by decide +kernel)) (Block.ok.part holds11_4 0 2461 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 3317 670) (Block.part data11_3 0 2915))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3317 670 (by decide +kernel)) (Block.ok.part holds11_3 0 2915 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3453 534) (Block.part data11_2 0 3317))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3453 534 (by decide +kernel)) (Block.ok.part holds11_2 0 3317 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3612 374) (Block.part data11_1 0 3453))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3612 374 (by decide +kernel)) (Block.ok.part holds11_1 0 3453 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3612)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3612 (by decide +kernel))

theorem holds9_17 : Block.ok 20 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_15 3923 29) data10_16)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 3923 29 (by decide +kernel)) holds10_16)

theorem holds9_16 : Block.ok 20 data9_16 :=
  Block.pass (b := (Block.part data10_15 13 3910)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_15 13 3910 (by decide +kernel))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_14 151 3801) (Block.part data10_15 0 13))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 151 3801 (by decide +kernel)) (Block.ok.part holds10_15 0 13 (by decide +kernel)))

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_13 395 3557) (Block.part data10_14 0 151))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 395 3557 (by decide +kernel)) (Block.ok.part holds10_14 0 151 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_12 702 3250) (Block.part data10_13 0 395))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 702 3250 (by decide +kernel)) (Block.ok.part holds10_13 0 395 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_11 850 3102) (Block.part data10_12 0 702))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 850 3102 (by decide +kernel)) (Block.ok.part holds10_12 0 702 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_10 1195 2757) (Block.part data10_11 0 850))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 1195 2757 (by decide +kernel)) (Block.ok.part holds10_11 0 850 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_9 1436 2516) (Block.part data10_10 0 1195))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 1436 2516 (by decide +kernel)) (Block.ok.part holds10_10 0 1195 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_8 1677 2276) (Block.part data10_9 0 1436))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 1677 2276 (by decide +kernel)) (Block.ok.part holds10_9 0 1436 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_7 1924 2028) (Block.part data10_8 0 1677))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 1924 2028 (by decide +kernel)) (Block.ok.part holds10_8 0 1677 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_6 2254 1698) (Block.part data10_7 0 1924))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2254 1698 (by decide +kernel)) (Block.ok.part holds10_7 0 1924 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_5 2584 1368) (Block.part data10_6 0 2254))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2584 1368 (by decide +kernel)) (Block.ok.part holds10_6 0 2254 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_4 3024 928) (Block.part data10_5 0 2584))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3024 928 (by decide +kernel)) (Block.ok.part holds10_5 0 2584 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_3 3368 584) (Block.part data10_4 0 3024))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3368 584 (by decide +kernel)) (Block.ok.part holds10_4 0 3024 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_2 3536 416) (Block.part data10_3 0 3368))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3536 416 (by decide +kernel)) (Block.ok.part holds10_3 0 3368 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3494 458) (Block.part data10_2 0 3536))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3494 458 (by decide +kernel)) (Block.ok.part holds10_2 0 3536 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3574 378) (Block.part data10_1 0 3494))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3574 378 (by decide +kernel)) (Block.ok.part holds10_1 0 3494 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3574)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3574 (by decide +kernel))

theorem holds8_15 : Block.ok 20 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_16 3172 678) data9_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 3172 678 (by decide +kernel)) holds9_17)

theorem holds8_14 : Block.ok 20 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_15 2645 1205) (Block.part data9_16 0 3172))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2645 1205 (by decide +kernel)) (Block.ok.part holds9_16 0 3172 (by decide +kernel)))

theorem holds8_13 : Block.ok 20 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_14 2093 1757) (Block.part data9_15 0 2645))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2093 1757 (by decide +kernel)) (Block.ok.part holds9_15 0 2645 (by decide +kernel)))
