module

public import PeakReview.Proofs.Edge20S007.Part00013

/-! Terminal root 20. The kernel checks every transition on 163,394 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_10 : Block.ok 20 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_10 3598 177) (Block.add data25_11 (Block.part data25_12 0 488)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 3598 177 (by decide +kernel)) (Block.ok.add holds25_11 (Block.ok.part holds25_12 0 488 (by decide +kernel))))

theorem holds24_9 : Block.ok 20 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_9 2883 892) (Block.part data25_10 0 3598))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 2883 892 (by decide +kernel)) (Block.ok.part holds25_10 0 3598 (by decide +kernel)))

theorem holds24_8 : Block.ok 20 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_8 2389 1386) (Block.part data25_9 0 2883))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 2389 1386 (by decide +kernel)) (Block.ok.part holds25_9 0 2883 (by decide +kernel)))

theorem holds24_7 : Block.ok 20 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_7 1995 1780) (Block.part data25_8 0 2389))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 1995 1780 (by decide +kernel)) (Block.ok.part holds25_8 0 2389 (by decide +kernel)))

theorem holds24_6 : Block.ok 20 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_6 1664 2112) (Block.part data25_7 0 1995))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 1664 2112 (by decide +kernel)) (Block.ok.part holds25_7 0 1995 (by decide +kernel)))

theorem holds24_5 : Block.ok 20 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 1485 2290) (Block.part data25_6 0 1664))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1485 2290 (by decide +kernel)) (Block.ok.part holds25_6 0 1664 (by decide +kernel)))

theorem holds24_4 : Block.ok 20 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_4 1477 2298) (Block.part data25_5 0 1485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1477 2298 (by decide +kernel)) (Block.ok.part holds25_5 0 1485 (by decide +kernel)))

theorem holds24_3 : Block.ok 20 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 1561 2214) (Block.part data25_4 0 1477))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 1561 2214 (by decide +kernel)) (Block.ok.part holds25_4 0 1477 (by decide +kernel)))

theorem holds24_2 : Block.ok 20 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 1360 2415) (Block.part data25_3 0 1561))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 1360 2415 (by decide +kernel)) (Block.ok.part holds25_3 0 1561 (by decide +kernel)))

theorem holds24_1 : Block.ok 20 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 767 3008) (Block.part data25_2 0 1360))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 767 3008 (by decide +kernel)) (Block.ok.part holds25_2 0 1360 (by decide +kernel)))

theorem holds24_0 : Block.ok 20 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 767))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 767 (by decide +kernel)))

theorem holds23_13 : Block.ok 20 data23_13 :=
  Block.pass (b := (Block.part data24_13 611 3205)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_13 611 3205 (by decide +kernel))

theorem holds23_12 : Block.ok 20 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_12 1672 2143) (Block.part data24_13 0 611))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 1672 2143 (by decide +kernel)) (Block.ok.part holds24_13 0 611 (by decide +kernel)))

theorem holds23_11 : Block.ok 20 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_11 2970 845) (Block.part data24_12 0 1672))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 2970 845 (by decide +kernel)) (Block.ok.part holds24_12 0 1672 (by decide +kernel)))

theorem holds23_10 : Block.ok 20 data23_10 :=
  Block.pass (b := (Block.part data24_11 396 2574)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_11 396 2574 (by decide +kernel))

theorem holds23_9 : Block.ok 20 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_10 225 3591) (Block.part data24_11 0 396))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 225 3591 (by decide +kernel)) (Block.ok.part holds24_11 0 396 (by decide +kernel)))

theorem holds23_8 : Block.ok 20 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_8 3113 702) (Block.add data24_9 (Block.part data24_10 0 225)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 3113 702 (by decide +kernel)) (Block.ok.add holds24_9 (Block.ok.part holds24_10 0 225 (by decide +kernel))))

theorem holds23_7 : Block.ok 20 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 2434 1381) (Block.part data24_8 0 3113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 2434 1381 (by decide +kernel)) (Block.ok.part holds24_8 0 3113 (by decide +kernel)))

theorem holds23_6 : Block.ok 20 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_6 2039 1777) (Block.part data24_7 0 2434))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 2039 1777 (by decide +kernel)) (Block.ok.part holds24_7 0 2434 (by decide +kernel)))

theorem holds23_5 : Block.ok 20 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_5 1704 2111) (Block.part data24_6 0 2039))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 1704 2111 (by decide +kernel)) (Block.ok.part holds24_6 0 2039 (by decide +kernel)))

theorem holds23_4 : Block.ok 20 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 1472 2343) (Block.part data24_5 0 1704))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1472 2343 (by decide +kernel)) (Block.ok.part holds24_5 0 1704 (by decide +kernel)))

theorem holds23_3 : Block.ok 20 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 1338 2478) (Block.part data24_4 0 1472))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1338 2478 (by decide +kernel)) (Block.ok.part holds24_4 0 1472 (by decide +kernel)))

theorem holds23_2 : Block.ok 20 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 1208 2607) (Block.part data24_3 0 1338))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 1208 2607 (by decide +kernel)) (Block.ok.part holds24_3 0 1338 (by decide +kernel)))

theorem holds23_1 : Block.ok 20 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 891 2924) (Block.part data24_2 0 1208))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 891 2924 (by decide +kernel)) (Block.ok.part holds24_2 0 1208 (by decide +kernel)))

theorem holds23_0 : Block.ok 20 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 891))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 891 (by decide +kernel)))

theorem holds22_15 : Block.ok 20 data22_15 :=
  Block.pass (b := (Block.part data23_13 1370 2598)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_13 1370 2598 (by decide +kernel))

theorem holds22_14 : Block.ok 20 data22_14 :=
  Block.pass (b := (Block.add (Block.part data23_12 2470 1498) (Block.part data23_13 0 1370))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 2470 1498 (by decide +kernel)) (Block.ok.part holds23_13 0 1370 (by decide +kernel)))

theorem holds22_13 : Block.ok 20 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_11 3726 241) (Block.part data23_12 0 2470))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 3726 241 (by decide +kernel)) (Block.ok.part holds23_12 0 2470 (by decide +kernel)))

theorem holds22_12 : Block.ok 20 data22_12 :=
  Block.pass (b := (Block.part data23_11 1355 2371)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_11 1355 2371 (by decide +kernel))

theorem holds22_11 : Block.ok 20 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_10 2888 1080) (Block.part data23_11 0 1355))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 2888 1080 (by decide +kernel)) (Block.ok.part holds23_11 0 1355 (by decide +kernel)))

theorem holds22_10 : Block.ok 20 data22_10 :=
  Block.pass (b := (Block.part data23_10 244 2644)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_10 244 2644 (by decide +kernel))

theorem holds22_9 : Block.ok 20 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_9 904 3064) (Block.part data23_10 0 244))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 904 3064 (by decide +kernel)) (Block.ok.part holds23_10 0 244 (by decide +kernel)))

theorem holds22_8 : Block.ok 20 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_8 1026 2941) (Block.part data23_9 0 904))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 1026 2941 (by decide +kernel)) (Block.ok.part holds23_9 0 904 (by decide +kernel)))

theorem holds22_7 : Block.ok 20 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_7 1065 2903) (Block.part data23_8 0 1026))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 1065 2903 (by decide +kernel)) (Block.ok.part holds23_8 0 1026 (by decide +kernel)))

theorem holds22_6 : Block.ok 20 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_6 977 2991) (Block.part data23_7 0 1065))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 977 2991 (by decide +kernel)) (Block.ok.part holds23_7 0 1065 (by decide +kernel)))

theorem holds22_5 : Block.ok 20 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_5 955 3012) (Block.part data23_6 0 977))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 955 3012 (by decide +kernel)) (Block.ok.part holds23_6 0 977 (by decide +kernel)))

theorem holds22_4 : Block.ok 20 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_4 879 3089) (Block.part data23_5 0 955))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 879 3089 (by decide +kernel)) (Block.ok.part holds23_5 0 955 (by decide +kernel)))

theorem holds22_3 : Block.ok 20 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_3 785 3183) (Block.part data23_4 0 879))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 785 3183 (by decide +kernel)) (Block.ok.part holds23_4 0 879 (by decide +kernel)))

theorem holds22_2 : Block.ok 20 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_2 823 3144) (Block.part data23_3 0 785))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 823 3144 (by decide +kernel)) (Block.ok.part holds23_3 0 785 (by decide +kernel)))

theorem holds22_1 : Block.ok 20 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_1 620 3348) (Block.part data23_2 0 823))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 620 3348 (by decide +kernel)) (Block.ok.part holds23_2 0 823 (by decide +kernel)))

theorem holds22_0 : Block.ok 20 data22_0 :=
  Block.pass (b := (Block.add data23_0 (Block.part data23_1 0 620))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds23_0 (Block.ok.part holds23_1 0 620 (by decide +kernel)))

theorem holds21_17 : Block.ok 20 data21_17 :=
  Block.pass (b := (Block.part data22_15 1502 2377)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_15 1502 2377 (by decide +kernel))
