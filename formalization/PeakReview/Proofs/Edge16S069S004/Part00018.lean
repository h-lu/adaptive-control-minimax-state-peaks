module

public import PeakReview.Proofs.Edge16S069S004.Part00013

/-! Terminal root 16. The kernel checks every transition on 99,704 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 305 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_15 2530 1405) data2_16)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_15 2530 1405 (by decide +kernel)) holds2_16)

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_14 1057 2879) (Block.part data2_15 0 2530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 1057 2879 (by decide +kernel)) (Block.ok.part holds2_15 0 2530 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_12 3750 186) (Block.add data2_13 (Block.part data2_14 0 1057)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 3750 186 (by decide +kernel)) (Block.ok.add holds2_13 (Block.ok.part holds2_14 0 1057 (by decide +kernel))))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_11 2560 1375) (Block.part data2_12 0 3750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 2560 1375 (by decide +kernel)) (Block.ok.part holds2_12 0 3750 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_10 1437 2499) (Block.part data2_11 0 2560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 1437 2499 (by decide +kernel)) (Block.ok.part holds2_11 0 2560 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_9 351 3584) (Block.part data2_10 0 1437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 351 3584 (by decide +kernel)) (Block.ok.part holds2_10 0 1437 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_7 3137 798) (Block.add data2_8 (Block.part data2_9 0 351)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3137 798 (by decide +kernel)) (Block.ok.add holds2_8 (Block.ok.part holds2_9 0 351 (by decide +kernel))))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_6 1747 2189) (Block.part data2_7 0 3137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1747 2189 (by decide +kernel)) (Block.ok.part holds2_7 0 3137 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_5 418 3517) (Block.part data2_6 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 418 3517 (by decide +kernel)) (Block.ok.part holds2_6 0 1747 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 3097 838) (Block.add data2_4 (Block.part data2_5 0 418)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3097 838 (by decide +kernel)) (Block.ok.add holds2_4 (Block.ok.part holds2_5 0 418 (by decide +kernel))))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 2033 1903) (Block.part data2_3 0 3097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2033 1903 (by decide +kernel)) (Block.ok.part holds2_3 0 3097 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 983 2952) (Block.part data2_2 0 2033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 983 2952 (by decide +kernel)) (Block.ok.part holds2_2 0 2033 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 983 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_11 3081 900) data1_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3081 900 (by decide +kernel)) holds1_12)

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_10 2366 1615) (Block.part data1_11 0 3081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 2366 1615 (by decide +kernel)) (Block.ok.part holds1_11 0 3081 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 1826 2155) (Block.part data1_10 0 2366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 1826 2155 (by decide +kernel)) (Block.ok.part holds1_10 0 2366 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_8 1290 2691) (Block.part data1_9 0 1826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 1290 2691 (by decide +kernel)) (Block.ok.part holds1_9 0 1826 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_7 777 3204) (Block.part data1_8 0 1290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 777 3204 (by decide +kernel)) (Block.ok.part holds1_8 0 1290 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_6 309 3671) (Block.part data1_7 0 777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 309 3671 (by decide +kernel)) (Block.ok.part holds1_7 0 777 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 3555 426) (Block.add data1_5 (Block.part data1_6 0 309)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 3555 426 (by decide +kernel)) (Block.ok.add holds1_5 (Block.ok.part holds1_6 0 309 (by decide +kernel))))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 2722 1259) (Block.part data1_4 0 3555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 2722 1259 (by decide +kernel)) (Block.ok.part holds1_4 0 3555 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 1747 2234) (Block.part data1_3 0 2722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1747 2234 (by decide +kernel)) (Block.ok.part holds1_3 0 2722 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 877 3104) (Block.part data1_2 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 877 3104 (by decide +kernel)) (Block.ok.part holds1_2 0 1747 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 877 (by decide +kernel)))
