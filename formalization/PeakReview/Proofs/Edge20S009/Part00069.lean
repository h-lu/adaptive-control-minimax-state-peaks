module

public import PeakReview.Proofs.Edge20S009.Part00062

/-! Terminal root 20. The kernel checks every transition on 163,538 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_13 911 3068) (Block.part data11_14 0 468))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 911 3068 (by decide +kernel)) (Block.ok.part holds11_14 0 468 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_12 1331 2649) (Block.part data11_13 0 911))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 1331 2649 (by decide +kernel)) (Block.ok.part holds11_13 0 911 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_11 1642 2337) (Block.part data11_12 0 1331))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 1642 2337 (by decide +kernel)) (Block.ok.part holds11_12 0 1331 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_10 1909 2071) (Block.part data11_11 0 1642))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 1909 2071 (by decide +kernel)) (Block.ok.part holds11_11 0 1642 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_9 2171 1808) (Block.part data11_10 0 1909))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 2171 1808 (by decide +kernel)) (Block.ok.part holds11_10 0 1909 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_8 2332 1648) (Block.part data11_9 0 2171))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 2332 1648 (by decide +kernel)) (Block.ok.part holds11_9 0 2171 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_7 2506 1473) (Block.part data11_8 0 2332))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 2506 1473 (by decide +kernel)) (Block.ok.part holds11_8 0 2332 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 2690 1290) (Block.part data11_7 0 2506))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 2690 1290 (by decide +kernel)) (Block.ok.part holds11_7 0 2506 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_5 2899 1080) (Block.part data11_6 0 2690))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 2899 1080 (by decide +kernel)) (Block.ok.part holds11_6 0 2690 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_4 3117 863) (Block.part data11_5 0 2899))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3117 863 (by decide +kernel)) (Block.ok.part holds11_5 0 2899 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 3414 565) (Block.part data11_4 0 3117))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3414 565 (by decide +kernel)) (Block.ok.part holds11_4 0 3117 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 3492 488) (Block.part data11_3 0 3414))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3492 488 (by decide +kernel)) (Block.ok.part holds11_3 0 3414 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3628 351) (Block.part data11_2 0 3492))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3628 351 (by decide +kernel)) (Block.ok.part holds11_2 0 3492 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3752 227) (Block.part data11_1 0 3628))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3752 227 (by decide +kernel)) (Block.ok.part holds11_1 0 3628 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3752)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3752 (by decide +kernel))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_14 3088 704) data10_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 3088 704 (by decide +kernel)) holds10_15)

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_13 2529 1263) (Block.part data10_14 0 3088))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 2529 1263 (by decide +kernel)) (Block.ok.part holds10_14 0 3088 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_12 1963 1830) (Block.part data10_13 0 2529))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 1963 1830 (by decide +kernel)) (Block.ok.part holds10_13 0 2529 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_11 1480 2312) (Block.part data10_12 0 1963))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 1480 2312 (by decide +kernel)) (Block.ok.part holds10_12 0 1963 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_10 996 2796) (Block.part data10_11 0 1480))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 996 2796 (by decide +kernel)) (Block.ok.part holds10_11 0 1480 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_9 377 3416) (Block.part data10_10 0 996))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 377 3416 (by decide +kernel)) (Block.ok.part holds10_10 0 996 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_7 3588 204) (Block.add data10_8 (Block.part data10_9 0 377)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3588 204 (by decide +kernel)) (Block.ok.add holds10_8 (Block.ok.part holds10_9 0 377 (by decide +kernel))))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 2953 840) (Block.part data10_7 0 3588))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2953 840 (by decide +kernel)) (Block.ok.part holds10_7 0 3588 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 2450 1342) (Block.part data10_6 0 2953))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2450 1342 (by decide +kernel)) (Block.ok.part holds10_6 0 2953 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 1852 1940) (Block.part data10_5 0 2450))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 1852 1940 (by decide +kernel)) (Block.ok.part holds10_5 0 2450 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 1231 2562) (Block.part data10_4 0 1852))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 1231 2562 (by decide +kernel)) (Block.ok.part holds10_4 0 1852 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 721 3071) (Block.part data10_3 0 1231))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 721 3071 (by decide +kernel)) (Block.ok.part holds10_3 0 1231 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 338 3454) (Block.part data10_2 0 721))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 338 3454 (by decide +kernel)) (Block.ok.part holds10_2 0 721 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 338))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 338 (by decide +kernel)))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_12 3303 676) data9_13)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 3303 676 (by decide +kernel)) holds9_13)

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_11 2575 1404) (Block.part data9_12 0 3303))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2575 1404 (by decide +kernel)) (Block.ok.part holds9_12 0 3303 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_10 1900 2080) (Block.part data9_11 0 2575))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1900 2080 (by decide +kernel)) (Block.ok.part holds9_11 0 2575 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_9 1427 2552) (Block.part data9_10 0 1900))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 1427 2552 (by decide +kernel)) (Block.ok.part holds9_10 0 1900 (by decide +kernel)))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_8 882 3097) (Block.part data9_9 0 1427))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 882 3097 (by decide +kernel)) (Block.ok.part holds9_9 0 1427 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 289 3690) (Block.part data9_8 0 882))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 289 3690 (by decide +kernel)) (Block.ok.part holds9_8 0 882 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_5 3556 423) (Block.add data9_6 (Block.part data9_7 0 289)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3556 423 (by decide +kernel)) (Block.ok.add holds9_6 (Block.ok.part holds9_7 0 289 (by decide +kernel))))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 2908 1071) (Block.part data9_5 0 3556))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2908 1071 (by decide +kernel)) (Block.ok.part holds9_5 0 3556 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 2189 1791) (Block.part data9_4 0 2908))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2189 1791 (by decide +kernel)) (Block.ok.part holds9_4 0 2908 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 1449 2530) (Block.part data9_3 0 2189))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1449 2530 (by decide +kernel)) (Block.ok.part holds9_3 0 2189 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 719 3260) (Block.part data9_2 0 1449))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 719 3260 (by decide +kernel)) (Block.ok.part holds9_2 0 1449 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 719))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 719 (by decide +kernel)))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_10 2411 1504) data8_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2411 1504 (by decide +kernel)) holds8_11)
