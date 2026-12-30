module

public import PeakReview.Proofs.Edge16S110S011.Part00041

/-! Terminal root 16. The kernel checks every transition on 163,780 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 1405 2604) (Block.part data4_8 0 2386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1405 2604 (by decide +kernel)) (Block.ok.part holds4_8 0 2386 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 450 3559) (Block.part data4_7 0 1405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 450 3559 (by decide +kernel)) (Block.ok.part holds4_7 0 1405 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 3529 480) (Block.add data4_5 (Block.part data4_6 0 450)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3529 480 (by decide +kernel)) (Block.ok.add holds4_5 (Block.ok.part holds4_6 0 450 (by decide +kernel))))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2647 1362) (Block.part data4_4 0 3529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2647 1362 (by decide +kernel)) (Block.ok.part holds4_4 0 3529 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1693 2316) (Block.part data4_3 0 2647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1693 2316 (by decide +kernel)) (Block.ok.part holds4_3 0 2647 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 909 3100) (Block.part data4_2 0 1693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 909 3100 (by decide +kernel)) (Block.ok.part holds4_2 0 1693 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 909 (by decide +kernel)))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_16 3615 374) data3_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 3615 374 (by decide +kernel)) holds3_17)

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_15 3149 841) (Block.part data3_16 0 3615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 3149 841 (by decide +kernel)) (Block.ok.part holds3_16 0 3615 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_14 2604 1385) (Block.part data3_15 0 3149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 2604 1385 (by decide +kernel)) (Block.ok.part holds3_15 0 3149 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 2082 1908) (Block.part data3_14 0 2604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 2082 1908 (by decide +kernel)) (Block.ok.part holds3_14 0 2604 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 1518 2471) (Block.part data3_13 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 1518 2471 (by decide +kernel)) (Block.ok.part holds3_13 0 2082 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 1012 2978) (Block.part data3_12 0 1518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 1012 2978 (by decide +kernel)) (Block.ok.part holds3_12 0 1518 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 436 3553) (Block.part data3_11 0 1012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 436 3553 (by decide +kernel)) (Block.ok.part holds3_11 0 1012 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 3947 43) (Block.add data3_9 (Block.part data3_10 0 436)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3947 43 (by decide +kernel)) (Block.ok.add holds3_9 (Block.ok.part holds3_10 0 436 (by decide +kernel))))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 3367 622) (Block.part data3_8 0 3947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3367 622 (by decide +kernel)) (Block.ok.part holds3_8 0 3947 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 2745 1245) (Block.part data3_7 0 3367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2745 1245 (by decide +kernel)) (Block.ok.part holds3_7 0 3367 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 2082 1907) (Block.part data3_6 0 2745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2082 1907 (by decide +kernel)) (Block.ok.part holds3_6 0 2745 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1529 2461) (Block.part data3_5 0 2082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1529 2461 (by decide +kernel)) (Block.ok.part holds3_5 0 2082 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1101 2888) (Block.part data3_4 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1101 2888 (by decide +kernel)) (Block.ok.part holds3_4 0 1529 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 706 3284) (Block.part data3_3 0 1101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 706 3284 (by decide +kernel)) (Block.ok.part holds3_3 0 1101 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 353 3636) (Block.part data3_2 0 706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 353 3636 (by decide +kernel)) (Block.ok.part holds3_2 0 706 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 353 (by decide +kernel)))

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.part data2_15 193 3639)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_15 193 3639 (by decide +kernel))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_14 130 3701) (Block.part data2_15 0 193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 130 3701 (by decide +kernel)) (Block.ok.part holds2_15 0 193 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_12 3445 386) (Block.add data2_13 (Block.part data2_14 0 130)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 3445 386 (by decide +kernel)) (Block.ok.add holds2_13 (Block.ok.part holds2_14 0 130 (by decide +kernel))))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_11 2970 862) (Block.part data2_12 0 3445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 2970 862 (by decide +kernel)) (Block.ok.part holds2_12 0 3445 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 2613 1218) (Block.part data2_11 0 2970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 2613 1218 (by decide +kernel)) (Block.ok.part holds2_11 0 2970 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 2242 1589) (Block.part data2_10 0 2613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 2242 1589 (by decide +kernel)) (Block.ok.part holds2_10 0 2613 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 2100 1731) (Block.part data2_9 0 2242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 2100 1731 (by decide +kernel)) (Block.ok.part holds2_9 0 2242 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 1882 1950) (Block.part data2_8 0 2100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1882 1950 (by decide +kernel)) (Block.ok.part holds2_8 0 2100 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 1777 2054) (Block.part data2_7 0 1882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1777 2054 (by decide +kernel)) (Block.ok.part holds2_7 0 1882 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 1483 2348) (Block.part data2_6 0 1777))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1483 2348 (by decide +kernel)) (Block.ok.part holds2_6 0 1777 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1240 2591) (Block.part data2_5 0 1483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1240 2591 (by decide +kernel)) (Block.ok.part holds2_5 0 1483 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 941 2891) (Block.part data2_4 0 1240))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 941 2891 (by decide +kernel)) (Block.ok.part holds2_4 0 1240 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 624 3207) (Block.part data2_3 0 941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 624 3207 (by decide +kernel)) (Block.ok.part holds2_3 0 941 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 247 3584) (Block.part data2_2 0 624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 247 3584 (by decide +kernel)) (Block.ok.part holds2_2 0 624 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 247 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_13 3415 505) data1_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_13 3415 505 (by decide +kernel)) holds1_14)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_12 2900 1020) (Block.part data1_13 0 3415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 2900 1020 (by decide +kernel)) (Block.ok.part holds1_13 0 3415 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_11 2252 1668) (Block.part data1_12 0 2900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 2252 1668 (by decide +kernel)) (Block.ok.part holds1_12 0 2900 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_10 1709 2211) (Block.part data1_11 0 2252))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 1709 2211 (by decide +kernel)) (Block.ok.part holds1_11 0 2252 (by decide +kernel)))
