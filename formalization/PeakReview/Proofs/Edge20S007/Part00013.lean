module

public import PeakReview.Proofs.Edge20S007.Part00006

/-! Terminal root 20. The kernel checks every transition on 160,389 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds28_2 : Block.ok 20 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_1 3399 245) (Block.part data29_2 0 3018))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 3399 245 (by decide +kernel)) (Block.ok.part holds29_2 0 3018 (by decide +kernel)))

theorem holds28_1 : Block.ok 20 data28_1 :=
  Block.pass (b := (Block.add (Block.part data29_0 3483 160) (Block.part data29_1 0 3399))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 3483 160 (by decide +kernel)) (Block.ok.part holds29_1 0 3399 (by decide +kernel)))

theorem holds28_0 : Block.ok 20 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 3483)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 3483 (by decide +kernel))

theorem holds27_9 : Block.ok 20 data27_9 :=
  Block.pass (b := (Block.part data28_8 161 3723)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_8 161 3723 (by decide +kernel))

theorem holds27_8 : Block.ok 20 data27_8 :=
  Block.pass (b := (Block.add (Block.part data28_6 3639 244) (Block.add data28_7 (Block.part data28_8 0 161)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 3639 244 (by decide +kernel)) (Block.ok.add holds28_7 (Block.ok.part holds28_8 0 161 (by decide +kernel))))

theorem holds27_7 : Block.ok 20 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_5 3684 199) (Block.part data28_6 0 3639))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 3684 199 (by decide +kernel)) (Block.ok.part holds28_6 0 3639 (by decide +kernel)))

theorem holds27_6 : Block.ok 20 data27_6 :=
  Block.pass (b := (Block.part data28_5 153 3531)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_5 153 3531 (by decide +kernel))

theorem holds27_5 : Block.ok 20 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_4 712 3171) (Block.part data28_5 0 153))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 712 3171 (by decide +kernel)) (Block.ok.part holds28_5 0 153 (by decide +kernel)))

theorem holds27_4 : Block.ok 20 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_3 1410 2473) (Block.part data28_4 0 712))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 1410 2473 (by decide +kernel)) (Block.ok.part holds28_4 0 712 (by decide +kernel)))

theorem holds27_3 : Block.ok 20 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_2 2399 1484) (Block.part data28_3 0 1410))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 2399 1484 (by decide +kernel)) (Block.ok.part holds28_3 0 1410 (by decide +kernel)))

theorem holds27_2 : Block.ok 20 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_1 3120 763) (Block.part data28_2 0 2399))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 3120 763 (by decide +kernel)) (Block.ok.part holds28_2 0 2399 (by decide +kernel)))

theorem holds27_1 : Block.ok 20 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_0 3488 395) (Block.part data28_1 0 3120))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 3488 395 (by decide +kernel)) (Block.ok.part holds28_1 0 3120 (by decide +kernel)))

theorem holds27_0 : Block.ok 20 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 3488)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 3488 (by decide +kernel))

theorem holds26_11 : Block.ok 20 data26_11 :=
  Block.pass (b := (Block.part data27_9 1662 2007)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_9 1662 2007 (by decide +kernel))

theorem holds26_10 : Block.ok 20 data26_10 :=
  Block.pass (b := (Block.add (Block.part data27_8 1429 2239) (Block.part data27_9 0 1662))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 1429 2239 (by decide +kernel)) (Block.ok.part holds27_9 0 1662 (by decide +kernel)))

theorem holds26_9 : Block.ok 20 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_7 1549 2119) (Block.part data27_8 0 1429))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 1549 2119 (by decide +kernel)) (Block.ok.part holds27_8 0 1429 (by decide +kernel)))

theorem holds26_8 : Block.ok 20 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_6 1976 1693) (Block.part data27_7 0 1549))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 1976 1693 (by decide +kernel)) (Block.ok.part holds27_7 0 1549 (by decide +kernel)))

theorem holds26_7 : Block.ok 20 data26_7 :=
  Block.pass (b := (Block.add (Block.part data27_5 2553 1115) (Block.part data27_6 0 1976))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 2553 1115 (by decide +kernel)) (Block.ok.part holds27_6 0 1976 (by decide +kernel)))

theorem holds26_6 : Block.ok 20 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_4 3310 358) (Block.part data27_5 0 2553))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 3310 358 (by decide +kernel)) (Block.ok.part holds27_5 0 2553 (by decide +kernel)))

theorem holds26_5 : Block.ok 20 data26_5 :=
  Block.pass (b := (Block.part data27_4 452 2858)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_4 452 2858 (by decide +kernel))

theorem holds26_4 : Block.ok 20 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_3 1308 2361) (Block.part data27_4 0 452))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 1308 2361 (by decide +kernel)) (Block.ok.part holds27_4 0 452 (by decide +kernel)))

theorem holds26_3 : Block.ok 20 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_2 2268 1400) (Block.part data27_3 0 1308))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 2268 1400 (by decide +kernel)) (Block.ok.part holds27_3 0 1308 (by decide +kernel)))

theorem holds26_2 : Block.ok 20 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_1 2976 692) (Block.part data27_2 0 2268))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 2976 692 (by decide +kernel)) (Block.ok.part holds27_2 0 2268 (by decide +kernel)))

theorem holds26_1 : Block.ok 20 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 3402 266) (Block.part data27_1 0 2976))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 3402 266 (by decide +kernel)) (Block.ok.part holds27_1 0 2976 (by decide +kernel)))

theorem holds26_0 : Block.ok 20 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 3402)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 3402 (by decide +kernel))

theorem holds25_13 : Block.ok 20 data25_13 :=
  Block.pass (b := (Block.part data26_11 1660 2320)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_11 1660 2320 (by decide +kernel))

theorem holds25_12 : Block.ok 20 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_10 2761 1219) (Block.part data26_11 0 1660))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 2761 1219 (by decide +kernel)) (Block.ok.part holds26_11 0 1660 (by decide +kernel)))

theorem holds25_11 : Block.ok 20 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_9 2611 1369) (Block.part data26_10 0 2761))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 2611 1369 (by decide +kernel)) (Block.ok.part holds26_10 0 2761 (by decide +kernel)))

theorem holds25_10 : Block.ok 20 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_8 2684 1296) (Block.part data26_9 0 2611))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 2684 1296 (by decide +kernel)) (Block.ok.part holds26_9 0 2611 (by decide +kernel)))

theorem holds25_9 : Block.ok 20 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_7 2964 1016) (Block.part data26_8 0 2684))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 2964 1016 (by decide +kernel)) (Block.ok.part holds26_8 0 2684 (by decide +kernel)))

theorem holds25_8 : Block.ok 20 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_6 3394 586) (Block.part data26_7 0 2964))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 3394 586 (by decide +kernel)) (Block.ok.part holds26_7 0 2964 (by decide +kernel)))

theorem holds25_7 : Block.ok 20 data25_7 :=
  Block.pass (b := (Block.part data26_6 14 3380)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_6 14 3380 (by decide +kernel))

theorem holds25_6 : Block.ok 20 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_5 768 3212) (Block.part data26_6 0 14))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 768 3212 (by decide +kernel)) (Block.ok.part holds26_6 0 14 (by decide +kernel)))

theorem holds25_5 : Block.ok 20 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_4 1554 2426) (Block.part data26_5 0 768))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 1554 2426 (by decide +kernel)) (Block.ok.part holds26_5 0 768 (by decide +kernel)))

theorem holds25_4 : Block.ok 20 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_3 2474 1506) (Block.part data26_4 0 1554))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 2474 1506 (by decide +kernel)) (Block.ok.part holds26_4 0 1554 (by decide +kernel)))

theorem holds25_3 : Block.ok 20 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_2 3237 743) (Block.part data26_3 0 2474))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 3237 743 (by decide +kernel)) (Block.ok.part holds26_3 0 2474 (by decide +kernel)))

theorem holds25_2 : Block.ok 20 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 3608 372) (Block.part data26_2 0 3237))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 3608 372 (by decide +kernel)) (Block.ok.part holds26_2 0 3237 (by decide +kernel)))

theorem holds25_1 : Block.ok 20 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 3816 163) (Block.part data26_1 0 3608))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 3816 163 (by decide +kernel)) (Block.ok.part holds26_1 0 3608 (by decide +kernel)))

theorem holds25_0 : Block.ok 20 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 3816)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 3816 (by decide +kernel))

theorem holds24_13 : Block.ok 20 data24_13 :=
  Block.pass (b := (Block.part data25_13 1035 2741)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_13 1035 2741 (by decide +kernel))

theorem holds24_12 : Block.ok 20 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_12 2651 1124) (Block.part data25_13 0 1035))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 2651 1124 (by decide +kernel)) (Block.ok.part holds25_13 0 1035 (by decide +kernel)))

theorem holds24_11 : Block.ok 20 data24_11 :=
  Block.pass (b := (Block.part data25_12 488 2163)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_12 488 2163 (by decide +kernel))
