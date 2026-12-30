module

public import PeakReview.Proofs.Press8.Part00273

/-! Terminal root 8. The kernel checks every transition on 167,456 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_13 : Block.ok 8 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_15 3042 899) (Block.part data26_16 0 3366))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 3042 899 (by decide +kernel)) (Block.ok.part holds26_16 0 3366 (by decide +kernel)))

theorem holds25_12 : Block.ok 8 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_14 2728 1212) (Block.part data26_15 0 3042))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 2728 1212 (by decide +kernel)) (Block.ok.part holds26_15 0 3042 (by decide +kernel)))

theorem holds25_11 : Block.ok 8 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_13 2277 1664) (Block.part data26_14 0 2728))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 2277 1664 (by decide +kernel)) (Block.ok.part holds26_14 0 2728 (by decide +kernel)))

theorem holds25_10 : Block.ok 8 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_12 1752 2189) (Block.part data26_13 0 2277))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 1752 2189 (by decide +kernel)) (Block.ok.part holds26_13 0 2277 (by decide +kernel)))

theorem holds25_9 : Block.ok 8 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_11 1119 2822) (Block.part data26_12 0 1752))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 1119 2822 (by decide +kernel)) (Block.ok.part holds26_12 0 1752 (by decide +kernel)))

theorem holds25_8 : Block.ok 8 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_10 306 3635) (Block.part data26_11 0 1119))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 306 3635 (by decide +kernel)) (Block.ok.part holds26_11 0 1119 (by decide +kernel)))

theorem holds25_7 : Block.ok 8 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_8 3254 687) (Block.add data26_9 (Block.part data26_10 0 306)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 3254 687 (by decide +kernel)) (Block.ok.add holds26_9 (Block.ok.part holds26_10 0 306 (by decide +kernel))))

theorem holds25_6 : Block.ok 8 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_7 2147 1794) (Block.part data26_8 0 3254))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 2147 1794 (by decide +kernel)) (Block.ok.part holds26_8 0 3254 (by decide +kernel)))

theorem holds25_5 : Block.ok 8 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_6 1118 2823) (Block.part data26_7 0 2147))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 1118 2823 (by decide +kernel)) (Block.ok.part holds26_7 0 2147 (by decide +kernel)))

theorem holds25_4 : Block.ok 8 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_5 260 3681) (Block.part data26_6 0 1118))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 260 3681 (by decide +kernel)) (Block.ok.part holds26_6 0 1118 (by decide +kernel)))

theorem holds25_3 : Block.ok 8 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_3 3161 780) (Block.add data26_4 (Block.part data26_5 0 260)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 3161 780 (by decide +kernel)) (Block.ok.add holds26_4 (Block.ok.part holds26_5 0 260 (by decide +kernel))))

theorem holds25_2 : Block.ok 8 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 2167 1774) (Block.part data26_3 0 3161))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2167 1774 (by decide +kernel)) (Block.ok.part holds26_3 0 3161 (by decide +kernel)))

theorem holds25_1 : Block.ok 8 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 1203 2738) (Block.part data26_2 0 2167))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1203 2738 (by decide +kernel)) (Block.ok.part holds26_2 0 2167 (by decide +kernel)))

theorem holds25_0 : Block.ok 8 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 1203))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 1203 (by decide +kernel)))

theorem holds24_14 : Block.ok 8 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_14 3894 125) data25_15)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 3894 125 (by decide +kernel)) holds25_15)

theorem holds24_13 : Block.ok 8 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_13 3843 176) (Block.part data25_14 0 3894))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 3843 176 (by decide +kernel)) (Block.ok.part holds25_14 0 3894 (by decide +kernel)))

theorem holds24_12 : Block.ok 8 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_12 3753 266) (Block.part data25_13 0 3843))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 3753 266 (by decide +kernel)) (Block.ok.part holds25_13 0 3843 (by decide +kernel)))

theorem holds24_11 : Block.ok 8 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_11 3824 195) (Block.part data25_12 0 3753))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 3824 195 (by decide +kernel)) (Block.ok.part holds25_12 0 3753 (by decide +kernel)))

theorem holds24_10 : Block.ok 8 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_10 3656 363) (Block.part data25_11 0 3824))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 3656 363 (by decide +kernel)) (Block.ok.part holds25_11 0 3824 (by decide +kernel)))

theorem holds24_9 : Block.ok 8 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_9 3548 471) (Block.part data25_10 0 3656))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 3548 471 (by decide +kernel)) (Block.ok.part holds25_10 0 3656 (by decide +kernel)))

theorem holds24_8 : Block.ok 8 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_8 3438 581) (Block.part data25_9 0 3548))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 3438 581 (by decide +kernel)) (Block.ok.part holds25_9 0 3548 (by decide +kernel)))

theorem holds24_7 : Block.ok 8 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_7 3092 927) (Block.part data25_8 0 3438))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 3092 927 (by decide +kernel)) (Block.ok.part holds25_8 0 3438 (by decide +kernel)))

theorem holds24_6 : Block.ok 8 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_6 2658 1361) (Block.part data25_7 0 3092))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 2658 1361 (by decide +kernel)) (Block.ok.part holds25_7 0 3092 (by decide +kernel)))

theorem holds24_5 : Block.ok 8 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_5 2171 1848) (Block.part data25_6 0 2658))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 2171 1848 (by decide +kernel)) (Block.ok.part holds25_6 0 2658 (by decide +kernel)))

theorem holds24_4 : Block.ok 8 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_4 1851 2168) (Block.part data25_5 0 2171))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1851 2168 (by decide +kernel)) (Block.ok.part holds25_5 0 2171 (by decide +kernel)))

theorem holds24_3 : Block.ok 8 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_3 1447 2572) (Block.part data25_4 0 1851))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 1447 2572 (by decide +kernel)) (Block.ok.part holds25_4 0 1851 (by decide +kernel)))

theorem holds24_2 : Block.ok 8 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 954 3065) (Block.part data25_3 0 1447))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 954 3065 (by decide +kernel)) (Block.ok.part holds25_3 0 1447 (by decide +kernel)))

theorem holds24_1 : Block.ok 8 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 580 3439) (Block.part data25_2 0 954))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 580 3439 (by decide +kernel)) (Block.ok.part holds25_2 0 954 (by decide +kernel)))

theorem holds24_0 : Block.ok 8 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 580))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 580 (by decide +kernel)))

theorem holds23_12 : Block.ok 8 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_13 3231 738) data24_14)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 3231 738 (by decide +kernel)) holds24_14)

theorem holds23_11 : Block.ok 8 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_12 2507 1461) (Block.part data24_13 0 3231))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 2507 1461 (by decide +kernel)) (Block.ok.part holds24_13 0 3231 (by decide +kernel)))

theorem holds23_10 : Block.ok 8 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_11 1680 2289) (Block.part data24_12 0 2507))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 1680 2289 (by decide +kernel)) (Block.ok.part holds24_12 0 2507 (by decide +kernel)))

theorem holds23_9 : Block.ok 8 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_10 1025 2944) (Block.part data24_11 0 1680))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 1025 2944 (by decide +kernel)) (Block.ok.part holds24_11 0 1680 (by decide +kernel)))

theorem holds23_8 : Block.ok 8 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_9 408 3560) (Block.part data24_10 0 1025))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 408 3560 (by decide +kernel)) (Block.ok.part holds24_10 0 1025 (by decide +kernel)))

theorem holds23_7 : Block.ok 8 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_7 3865 104) (Block.add data24_8 (Block.part data24_9 0 408)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 3865 104 (by decide +kernel)) (Block.ok.add holds24_8 (Block.ok.part holds24_9 0 408 (by decide +kernel))))

theorem holds23_6 : Block.ok 8 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_6 3248 720) (Block.part data24_7 0 3865))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 3248 720 (by decide +kernel)) (Block.ok.part holds24_7 0 3865 (by decide +kernel)))

theorem holds23_5 : Block.ok 8 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_5 2523 1446) (Block.part data24_6 0 3248))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 2523 1446 (by decide +kernel)) (Block.ok.part holds24_6 0 3248 (by decide +kernel)))

theorem holds23_4 : Block.ok 8 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_4 1957 2012) (Block.part data24_5 0 2523))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 1957 2012 (by decide +kernel)) (Block.ok.part holds24_5 0 2523 (by decide +kernel)))

theorem holds23_3 : Block.ok 8 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_3 1493 2475) (Block.part data24_4 0 1957))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 1493 2475 (by decide +kernel)) (Block.ok.part holds24_4 0 1957 (by decide +kernel)))

theorem holds23_2 : Block.ok 8 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 796 3173) (Block.part data24_3 0 1493))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 796 3173 (by decide +kernel)) (Block.ok.part holds24_3 0 1493 (by decide +kernel)))

theorem holds23_1 : Block.ok 8 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 361 3608) (Block.part data24_2 0 796))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 361 3608 (by decide +kernel)) (Block.ok.part holds24_2 0 796 (by decide +kernel)))

theorem holds23_0 : Block.ok 8 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 361))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 361 (by decide +kernel)))
