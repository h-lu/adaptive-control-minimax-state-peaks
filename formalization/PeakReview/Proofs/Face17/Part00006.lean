module

public import PeakReview.Proofs.LaneFace
public import PeakReview.Proofs.Face17.Data

/-! Terminal root 17. The kernel checks every transition on 156,630 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face17
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 17 := .inr (by decide)

theorem holds48_0 : Block.ok 17 data48_0 :=
  Block.pass (b := Block.empty) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds47_0 : Block.ok 17 data47_0 :=
  Block.pass (b := data48_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds48_0

theorem holds46_0 : Block.ok 17 data46_0 :=
  Block.pass (b := data47_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds47_0

theorem holds45_0 : Block.ok 17 data45_0 :=
  Block.pass (b := data46_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds46_0

theorem holds44_0 : Block.ok 17 data44_0 :=
  Block.pass (b := data45_0) (boundary 17 domain) domain
    (by decide +kernel)
    holds45_0

theorem holds43_1 : Block.ok 17 data43_1 :=
  Block.pass (b := (Block.part data44_0 1026 758)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_0 1026 758 (by decide +kernel))

theorem holds43_0 : Block.ok 17 data43_0 :=
  Block.pass (b := (Block.part data44_0 0 1026)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds44_0 0 1026 (by decide +kernel))

theorem holds42_1 : Block.ok 17 data42_1 :=
  Block.pass (b := (Block.part data43_1 196 1718)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_1 196 1718 (by decide +kernel))

theorem holds42_0 : Block.ok 17 data42_0 :=
  Block.pass (b := (Block.add data43_0 (Block.part data43_1 0 196))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add holds43_0 (Block.ok.part holds43_1 0 196 (by decide +kernel)))

theorem holds41_3 : Block.ok 17 data41_3 :=
  Block.pass (b := (Block.part data42_1 2135 1208)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_1 2135 1208 (by decide +kernel))

theorem holds41_2 : Block.ok 17 data41_2 :=
  Block.pass (b := (Block.part data42_1 472 1663)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_1 472 1663 (by decide +kernel))

theorem holds41_1 : Block.ok 17 data41_1 :=
  Block.pass (b := (Block.add (Block.part data42_0 2014 1329) (Block.part data42_1 0 472))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_0 2014 1329 (by decide +kernel)) (Block.ok.part holds42_1 0 472 (by decide +kernel)))

theorem holds41_0 : Block.ok 17 data41_0 :=
  Block.pass (b := (Block.part data42_0 0 2014)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_0 0 2014 (by decide +kernel))

theorem holds40_5 : Block.ok 17 data40_5 :=
  Block.pass (b := (Block.part data41_3 1306 1640)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_3 1306 1640 (by decide +kernel))

theorem holds40_4 : Block.ok 17 data40_4 :=
  Block.pass (b := (Block.add (Block.part data41_2 2213 733) (Block.part data41_3 0 1306))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_2 2213 733 (by decide +kernel)) (Block.ok.part holds41_3 0 1306 (by decide +kernel)))

theorem holds40_3 : Block.ok 17 data40_3 :=
  Block.pass (b := (Block.part data41_2 139 2074)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_2 139 2074 (by decide +kernel))

theorem holds40_2 : Block.ok 17 data40_2 :=
  Block.pass (b := (Block.add (Block.part data41_1 1120 1826) (Block.part data41_2 0 139))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_1 1120 1826 (by decide +kernel)) (Block.ok.part holds41_2 0 139 (by decide +kernel)))

theorem holds40_1 : Block.ok 17 data40_1 :=
  Block.pass (b := (Block.add (Block.part data41_0 2031 914) (Block.part data41_1 0 1120))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_0 2031 914 (by decide +kernel)) (Block.ok.part holds41_1 0 1120 (by decide +kernel)))

theorem holds40_0 : Block.ok 17 data40_0 :=
  Block.pass (b := (Block.part data41_0 0 2031)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_0 0 2031 (by decide +kernel))

theorem holds39_7 : Block.ok 17 data39_7 :=
  Block.pass (b := (Block.part data40_5 957 2097)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_5 957 2097 (by decide +kernel))

theorem holds39_6 : Block.ok 17 data39_6 :=
  Block.pass (b := (Block.add (Block.part data40_4 1914 1139) (Block.part data40_5 0 957))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_4 1914 1139 (by decide +kernel)) (Block.ok.part holds40_5 0 957 (by decide +kernel)))

theorem holds39_5 : Block.ok 17 data39_5 :=
  Block.pass (b := (Block.add (Block.part data40_3 2385 668) (Block.part data40_4 0 1914))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_3 2385 668 (by decide +kernel)) (Block.ok.part holds40_4 0 1914 (by decide +kernel)))

theorem holds39_4 : Block.ok 17 data39_4 :=
  Block.pass (b := (Block.part data40_3 20 2365)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_3 20 2365 (by decide +kernel))

theorem holds39_3 : Block.ok 17 data39_3 :=
  Block.pass (b := (Block.add (Block.part data40_2 991 2062) (Block.part data40_3 0 20))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_2 991 2062 (by decide +kernel)) (Block.ok.part holds40_3 0 20 (by decide +kernel)))

theorem holds39_2 : Block.ok 17 data39_2 :=
  Block.pass (b := (Block.add (Block.part data40_1 1594 1459) (Block.part data40_2 0 991))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_1 1594 1459 (by decide +kernel)) (Block.ok.part holds40_2 0 991 (by decide +kernel)))

theorem holds39_1 : Block.ok 17 data39_1 :=
  Block.pass (b := (Block.add (Block.part data40_0 2208 845) (Block.part data40_1 0 1594))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_0 2208 845 (by decide +kernel)) (Block.ok.part holds40_1 0 1594 (by decide +kernel)))

theorem holds39_0 : Block.ok 17 data39_0 :=
  Block.pass (b := (Block.part data40_0 0 2208)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_0 0 2208 (by decide +kernel))

theorem holds38_9 : Block.ok 17 data38_9 :=
  Block.pass (b := (Block.part data39_7 782 2437)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_7 782 2437 (by decide +kernel))

theorem holds38_8 : Block.ok 17 data38_8 :=
  Block.pass (b := (Block.add (Block.part data39_6 2172 1047) (Block.part data39_7 0 782))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_6 2172 1047 (by decide +kernel)) (Block.ok.part holds39_7 0 782 (by decide +kernel)))

theorem holds38_7 : Block.ok 17 data38_7 :=
  Block.pass (b := (Block.add (Block.part data39_5 2756 463) (Block.part data39_6 0 2172))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_5 2756 463 (by decide +kernel)) (Block.ok.part holds39_6 0 2172 (by decide +kernel)))

theorem holds38_6 : Block.ok 17 data38_6 :=
  Block.pass (b := (Block.add (Block.part data39_4 3178 41) (Block.part data39_5 0 2756))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_4 3178 41 (by decide +kernel)) (Block.ok.part holds39_5 0 2756 (by decide +kernel)))

theorem holds38_5 : Block.ok 17 data38_5 :=
  Block.pass (b := (Block.part data39_4 545 2633)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_4 545 2633 (by decide +kernel))

theorem holds38_4 : Block.ok 17 data38_4 :=
  Block.pass (b := (Block.add (Block.part data39_3 1395 1824) (Block.part data39_4 0 545))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_3 1395 1824 (by decide +kernel)) (Block.ok.part holds39_4 0 545 (by decide +kernel)))

theorem holds38_3 : Block.ok 17 data38_3 :=
  Block.pass (b := (Block.add (Block.part data39_2 1944 1275) (Block.part data39_3 0 1395))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_2 1944 1275 (by decide +kernel)) (Block.ok.part holds39_3 0 1395 (by decide +kernel)))

theorem holds38_2 : Block.ok 17 data38_2 :=
  Block.pass (b := (Block.add (Block.part data39_1 2224 995) (Block.part data39_2 0 1944))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_1 2224 995 (by decide +kernel)) (Block.ok.part holds39_2 0 1944 (by decide +kernel)))

theorem holds38_1 : Block.ok 17 data38_1 :=
  Block.pass (b := (Block.add (Block.part data39_0 2620 599) (Block.part data39_1 0 2224))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds39_0 2620 599 (by decide +kernel)) (Block.ok.part holds39_1 0 2224 (by decide +kernel)))

theorem holds38_0 : Block.ok 17 data38_0 :=
  Block.pass (b := (Block.part data39_0 0 2620)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds39_0 0 2620 (by decide +kernel))

theorem holds37_11 : Block.ok 17 data37_11 :=
  Block.pass (b := (Block.part data38_9 1015 2294)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_9 1015 2294 (by decide +kernel))

theorem holds37_10 : Block.ok 17 data37_10 :=
  Block.pass (b := (Block.add (Block.part data38_8 2064 1245) (Block.part data38_9 0 1015))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_8 2064 1245 (by decide +kernel)) (Block.ok.part holds38_9 0 1015 (by decide +kernel)))

theorem holds37_9 : Block.ok 17 data37_9 :=
  Block.pass (b := (Block.add (Block.part data38_7 3281 27) (Block.part data38_8 0 2064))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_7 3281 27 (by decide +kernel)) (Block.ok.part holds38_8 0 2064 (by decide +kernel)))

theorem holds37_8 : Block.ok 17 data37_8 :=
  Block.pass (b := (Block.part data38_7 556 2725)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_7 556 2725 (by decide +kernel))

theorem holds37_7 : Block.ok 17 data37_7 :=
  Block.pass (b := (Block.add (Block.part data38_6 1002 2307) (Block.part data38_7 0 556))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_6 1002 2307 (by decide +kernel)) (Block.ok.part holds38_7 0 556 (by decide +kernel)))

theorem holds37_6 : Block.ok 17 data37_6 :=
  Block.pass (b := (Block.add (Block.part data38_5 1394 1914) (Block.part data38_6 0 1002))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_5 1394 1914 (by decide +kernel)) (Block.ok.part holds38_6 0 1002 (by decide +kernel)))

theorem holds37_5 : Block.ok 17 data37_5 :=
  Block.pass (b := (Block.add (Block.part data38_4 1797 1512) (Block.part data38_5 0 1394))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_4 1797 1512 (by decide +kernel)) (Block.ok.part holds38_5 0 1394 (by decide +kernel)))

theorem holds37_4 : Block.ok 17 data37_4 :=
  Block.pass (b := (Block.add (Block.part data38_3 2231 1078) (Block.part data38_4 0 1797))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_3 2231 1078 (by decide +kernel)) (Block.ok.part holds38_4 0 1797 (by decide +kernel)))

theorem holds37_3 : Block.ok 17 data37_3 :=
  Block.pass (b := (Block.add (Block.part data38_2 2227 1081) (Block.part data38_3 0 2231))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_2 2227 1081 (by decide +kernel)) (Block.ok.part holds38_3 0 2231 (by decide +kernel)))

theorem holds37_2 : Block.ok 17 data37_2 :=
  Block.pass (b := (Block.add (Block.part data38_1 2338 971) (Block.part data38_2 0 2227))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_1 2338 971 (by decide +kernel)) (Block.ok.part holds38_2 0 2227 (by decide +kernel)))

theorem holds37_1 : Block.ok 17 data37_1 :=
  Block.pass (b := (Block.add (Block.part data38_0 2720 588) (Block.part data38_1 0 2338))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_0 2720 588 (by decide +kernel)) (Block.ok.part holds38_1 0 2338 (by decide +kernel)))

theorem holds37_0 : Block.ok 17 data37_0 :=
  Block.pass (b := (Block.part data38_0 0 2720)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_0 0 2720 (by decide +kernel))

theorem holds36_12 : Block.ok 17 data36_12 :=
  Block.pass (b := (Block.part data37_11 927 2434)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_11 927 2434 (by decide +kernel))

theorem holds36_11 : Block.ok 17 data36_11 :=
  Block.pass (b := (Block.add (Block.part data37_10 1482 1878) (Block.part data37_11 0 927))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_10 1482 1878 (by decide +kernel)) (Block.ok.part holds37_11 0 927 (by decide +kernel)))

theorem holds36_10 : Block.ok 17 data36_10 :=
  Block.pass (b := (Block.add (Block.part data37_9 2168 1192) (Block.part data37_10 0 1482))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_9 2168 1192 (by decide +kernel)) (Block.ok.part holds37_10 0 1482 (by decide +kernel)))

theorem holds36_9 : Block.ok 17 data36_9 :=
  Block.pass (b := (Block.add (Block.part data37_8 2818 542) (Block.part data37_9 0 2168))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_8 2818 542 (by decide +kernel)) (Block.ok.part holds37_9 0 2168 (by decide +kernel)))
