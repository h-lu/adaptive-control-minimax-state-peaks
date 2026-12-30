module

public import PeakReview.Proofs.Edge20S013.Part00076

/-! Terminal root 20. The kernel checks every transition on 163,981 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_3 3550 344) (Block.part data11_4 0 3653))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3550 344 (by decide +kernel)) (Block.ok.part holds11_4 0 3653 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_2 3625 269) (Block.part data11_3 0 3550))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 3625 269 (by decide +kernel)) (Block.ok.part holds11_3 0 3550 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_1 3617 277) (Block.part data11_2 0 3625))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3617 277 (by decide +kernel)) (Block.ok.part holds11_2 0 3625 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 3650 244) (Block.part data11_1 0 3617))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 3650 244 (by decide +kernel)) (Block.ok.part holds11_1 0 3617 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 3650)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 3650 (by decide +kernel))

theorem holds9_17 : Block.ok 20 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_18 3414 482) data10_19)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_18 3414 482 (by decide +kernel)) holds10_19)

theorem holds9_16 : Block.ok 20 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_17 2930 966) (Block.part data10_18 0 3414))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_17 2930 966 (by decide +kernel)) (Block.ok.part holds10_18 0 3414 (by decide +kernel)))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_16 2572 1324) (Block.part data10_17 0 2930))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_16 2572 1324 (by decide +kernel)) (Block.ok.part holds10_17 0 2930 (by decide +kernel)))

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_15 2092 1803) (Block.part data10_16 0 2572))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 2092 1803 (by decide +kernel)) (Block.ok.part holds10_16 0 2572 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_14 1659 2237) (Block.part data10_15 0 2092))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 1659 2237 (by decide +kernel)) (Block.ok.part holds10_15 0 2092 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_13 1361 2535) (Block.part data10_14 0 1659))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 1361 2535 (by decide +kernel)) (Block.ok.part holds10_14 0 1659 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_12 1016 2880) (Block.part data10_13 0 1361))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 1016 2880 (by decide +kernel)) (Block.ok.part holds10_13 0 1361 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_11 739 3157) (Block.part data10_12 0 1016))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 739 3157 (by decide +kernel)) (Block.ok.part holds10_12 0 1016 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_10 347 3548) (Block.part data10_11 0 739))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 347 3548 (by decide +kernel)) (Block.ok.part holds10_11 0 739 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_8 3810 86) (Block.add data10_9 (Block.part data10_10 0 347)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3810 86 (by decide +kernel)) (Block.ok.add holds10_9 (Block.ok.part holds10_10 0 347 (by decide +kernel))))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_7 3409 487) (Block.part data10_8 0 3810))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3409 487 (by decide +kernel)) (Block.ok.part holds10_8 0 3810 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 2951 945) (Block.part data10_7 0 3409))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 2951 945 (by decide +kernel)) (Block.ok.part holds10_7 0 3409 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 2587 1308) (Block.part data10_6 0 2951))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 2587 1308 (by decide +kernel)) (Block.ok.part holds10_6 0 2951 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 1964 1932) (Block.part data10_5 0 2587))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 1964 1932 (by decide +kernel)) (Block.ok.part holds10_5 0 2587 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 1467 2429) (Block.part data10_4 0 1964))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 1467 2429 (by decide +kernel)) (Block.ok.part holds10_4 0 1964 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 879 3017) (Block.part data10_3 0 1467))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 879 3017 (by decide +kernel)) (Block.ok.part holds10_3 0 1467 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 374 3522) (Block.part data10_2 0 879))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 374 3522 (by decide +kernel)) (Block.ok.part holds10_2 0 879 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 374))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 374 (by decide +kernel)))

theorem holds8_14 : Block.ok 20 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_16 3282 725) data9_17)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 3282 725 (by decide +kernel)) holds9_17)

theorem holds8_13 : Block.ok 20 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_15 2561 1445) (Block.part data9_16 0 3282))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 2561 1445 (by decide +kernel)) (Block.ok.part holds9_16 0 3282 (by decide +kernel)))

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_14 1781 2226) (Block.part data9_15 0 2561))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 1781 2226 (by decide +kernel)) (Block.ok.part holds9_15 0 2561 (by decide +kernel)))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_13 950 3056) (Block.part data9_14 0 1781))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 950 3056 (by decide +kernel)) (Block.ok.part holds9_14 0 1781 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_12 241 3766) (Block.part data9_13 0 950))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 241 3766 (by decide +kernel)) (Block.ok.part holds9_13 0 950 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_10 3405 602) (Block.add data9_11 (Block.part data9_12 0 241)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3405 602 (by decide +kernel)) (Block.ok.add holds9_11 (Block.ok.part holds9_12 0 241 (by decide +kernel))))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_9 2579 1427) (Block.part data9_10 0 3405))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2579 1427 (by decide +kernel)) (Block.ok.part holds9_10 0 3405 (by decide +kernel)))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_8 1740 2267) (Block.part data9_9 0 2579))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1740 2267 (by decide +kernel)) (Block.ok.part holds9_9 0 2579 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 967 3040) (Block.part data9_8 0 1740))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 967 3040 (by decide +kernel)) (Block.ok.part holds9_8 0 1740 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_6 127 3879) (Block.part data9_7 0 967))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 127 3879 (by decide +kernel)) (Block.ok.part holds9_7 0 967 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 3302 704) (Block.add data9_5 (Block.part data9_6 0 127)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3302 704 (by decide +kernel)) (Block.ok.add holds9_5 (Block.ok.part holds9_6 0 127 (by decide +kernel))))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 2404 1603) (Block.part data9_4 0 3302))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2404 1603 (by decide +kernel)) (Block.ok.part holds9_4 0 3302 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 1590 2416) (Block.part data9_3 0 2404))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1590 2416 (by decide +kernel)) (Block.ok.part holds9_3 0 2404 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 819 3188) (Block.part data9_2 0 1590))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 819 3188 (by decide +kernel)) (Block.ok.part holds9_2 0 1590 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 819))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 819 (by decide +kernel)))

theorem holds7_10 : Block.ok 20 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_13 2599 1232) data8_14)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 2599 1232 (by decide +kernel)) holds8_14)

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_12 1317 2514) (Block.part data8_13 0 2599))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1317 2514 (by decide +kernel)) (Block.ok.part holds8_13 0 2599 (by decide +kernel)))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_10 3795 36) (Block.add data8_11 (Block.part data8_12 0 1317)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 3795 36 (by decide +kernel)) (Block.ok.add holds8_11 (Block.ok.part holds8_12 0 1317 (by decide +kernel))))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_9 2334 1498) (Block.part data8_10 0 3795))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2334 1498 (by decide +kernel)) (Block.ok.part holds8_10 0 3795 (by decide +kernel)))
