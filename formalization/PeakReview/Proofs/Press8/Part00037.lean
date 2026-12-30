module

public import PeakReview.Proofs.Press8.Part00031

/-! Terminal root 8. The kernel checks every transition on 147,354 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds42_37 : Block.ok 8 data42_37 :=
  Block.pass (b := (Block.add (Block.part data43_26 1548 2479) (Block.part data43_27 0 612))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_26 1548 2479 (by decide +kernel)) (Block.ok.part holds43_27 0 612 (by decide +kernel)))

theorem holds42_36 : Block.ok 8 data42_36 :=
  Block.pass (b := (Block.add (Block.part data43_25 2690 1338) (Block.part data43_26 0 1548))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_25 2690 1338 (by decide +kernel)) (Block.ok.part holds43_26 0 1548 (by decide +kernel)))

theorem holds42_35 : Block.ok 8 data42_35 :=
  Block.pass (b := (Block.add (Block.part data43_24 3832 195) (Block.part data43_25 0 2690))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_24 3832 195 (by decide +kernel)) (Block.ok.part holds43_25 0 2690 (by decide +kernel)))

theorem holds42_34 : Block.ok 8 data42_34 :=
  Block.pass (b := (Block.part data43_24 641 3191)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_24 641 3191 (by decide +kernel))

theorem holds42_33 : Block.ok 8 data42_33 :=
  Block.pass (b := (Block.add (Block.part data43_23 1767 2261) (Block.part data43_24 0 641))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_23 1767 2261 (by decide +kernel)) (Block.ok.part holds43_24 0 641 (by decide +kernel)))

theorem holds42_32 : Block.ok 8 data42_32 :=
  Block.pass (b := (Block.add (Block.part data43_22 2773 1254) (Block.part data43_23 0 1767))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_22 2773 1254 (by decide +kernel)) (Block.ok.part holds43_23 0 1767 (by decide +kernel)))

theorem holds42_31 : Block.ok 8 data42_31 :=
  Block.pass (b := (Block.add (Block.part data43_21 3494 534) (Block.part data43_22 0 2773))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_21 3494 534 (by decide +kernel)) (Block.ok.part holds43_22 0 2773 (by decide +kernel)))

theorem holds42_30 : Block.ok 8 data42_30 :=
  Block.pass (b := (Block.part data43_21 736 2758)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_21 736 2758 (by decide +kernel))

theorem holds42_29 : Block.ok 8 data42_29 :=
  Block.pass (b := (Block.add (Block.part data43_20 1770 2257) (Block.part data43_21 0 736))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_20 1770 2257 (by decide +kernel)) (Block.ok.part holds43_21 0 736 (by decide +kernel)))

theorem holds42_28 : Block.ok 8 data42_28 :=
  Block.pass (b := (Block.add (Block.part data43_19 2598 1430) (Block.part data43_20 0 1770))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_19 2598 1430 (by decide +kernel)) (Block.ok.part holds43_20 0 1770 (by decide +kernel)))

theorem holds42_27 : Block.ok 8 data42_27 :=
  Block.pass (b := (Block.add (Block.part data43_18 3209 818) (Block.part data43_19 0 2598))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_18 3209 818 (by decide +kernel)) (Block.ok.part holds43_19 0 2598 (by decide +kernel)))

theorem holds42_26 : Block.ok 8 data42_26 :=
  Block.pass (b := (Block.add (Block.part data43_17 3816 212) (Block.part data43_18 0 3209))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_17 3816 212 (by decide +kernel)) (Block.ok.part holds43_18 0 3209 (by decide +kernel)))

theorem holds42_25 : Block.ok 8 data42_25 :=
  Block.pass (b := (Block.part data43_17 506 3310)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_17 506 3310 (by decide +kernel))

theorem holds42_24 : Block.ok 8 data42_24 :=
  Block.pass (b := (Block.add (Block.part data43_16 1257 2770) (Block.part data43_17 0 506))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_16 1257 2770 (by decide +kernel)) (Block.ok.part holds43_17 0 506 (by decide +kernel)))

theorem holds42_23 : Block.ok 8 data42_23 :=
  Block.pass (b := (Block.add (Block.part data43_15 2168 1860) (Block.part data43_16 0 1257))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_15 2168 1860 (by decide +kernel)) (Block.ok.part holds43_16 0 1257 (by decide +kernel)))

theorem holds42_22 : Block.ok 8 data42_22 :=
  Block.pass (b := (Block.add (Block.part data43_14 3235 792) (Block.part data43_15 0 2168))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_14 3235 792 (by decide +kernel)) (Block.ok.part holds43_15 0 2168 (by decide +kernel)))

theorem holds42_21 : Block.ok 8 data42_21 :=
  Block.pass (b := (Block.part data43_14 373 2862)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_14 373 2862 (by decide +kernel))

theorem holds42_20 : Block.ok 8 data42_20 :=
  Block.pass (b := (Block.add (Block.part data43_13 1532 2495) (Block.part data43_14 0 373))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_13 1532 2495 (by decide +kernel)) (Block.ok.part holds43_14 0 373 (by decide +kernel)))

theorem holds42_19 : Block.ok 8 data42_19 :=
  Block.pass (b := (Block.add (Block.part data43_12 2387 1641) (Block.part data43_13 0 1532))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_12 2387 1641 (by decide +kernel)) (Block.ok.part holds43_13 0 1532 (by decide +kernel)))

theorem holds42_18 : Block.ok 8 data42_18 :=
  Block.pass (b := (Block.add (Block.part data43_11 3229 798) (Block.part data43_12 0 2387))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_11 3229 798 (by decide +kernel)) (Block.ok.part holds43_12 0 2387 (by decide +kernel)))

theorem holds42_17 : Block.ok 8 data42_17 :=
  Block.pass (b := (Block.part data43_11 228 3001)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_11 228 3001 (by decide +kernel))

theorem holds42_16 : Block.ok 8 data42_16 :=
  Block.pass (b := (Block.add (Block.part data43_10 1291 2737) (Block.part data43_11 0 228))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_10 1291 2737 (by decide +kernel)) (Block.ok.part holds43_11 0 228 (by decide +kernel)))

theorem holds42_15 : Block.ok 8 data42_15 :=
  Block.pass (b := (Block.add (Block.part data43_9 2382 1645) (Block.part data43_10 0 1291))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_9 2382 1645 (by decide +kernel)) (Block.ok.part holds43_10 0 1291 (by decide +kernel)))

theorem holds42_14 : Block.ok 8 data42_14 :=
  Block.pass (b := (Block.add (Block.part data43_8 3477 551) (Block.part data43_9 0 2382))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_8 3477 551 (by decide +kernel)) (Block.ok.part holds43_9 0 2382 (by decide +kernel)))

theorem holds42_13 : Block.ok 8 data42_13 :=
  Block.pass (b := (Block.part data43_8 688 2789)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_8 688 2789 (by decide +kernel))

theorem holds42_12 : Block.ok 8 data42_12 :=
  Block.pass (b := (Block.add (Block.part data43_7 2024 2003) (Block.part data43_8 0 688))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_7 2024 2003 (by decide +kernel)) (Block.ok.part holds43_8 0 688 (by decide +kernel)))

theorem holds42_11 : Block.ok 8 data42_11 :=
  Block.pass (b := (Block.add (Block.part data43_6 3606 422) (Block.part data43_7 0 2024))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_6 3606 422 (by decide +kernel)) (Block.ok.part holds43_7 0 2024 (by decide +kernel)))

theorem holds42_10 : Block.ok 8 data42_10 :=
  Block.pass (b := (Block.part data43_6 1310 2296)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_6 1310 2296 (by decide +kernel))

theorem holds42_9 : Block.ok 8 data42_9 :=
  Block.pass (b := (Block.add (Block.part data43_5 3076 951) (Block.part data43_6 0 1310))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_5 3076 951 (by decide +kernel)) (Block.ok.part holds43_6 0 1310 (by decide +kernel)))

theorem holds42_8 : Block.ok 8 data42_8 :=
  Block.pass (b := (Block.part data43_5 471 2605)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_5 471 2605 (by decide +kernel))

theorem holds42_7 : Block.ok 8 data42_7 :=
  Block.pass (b := (Block.add (Block.part data43_4 1845 2183) (Block.part data43_5 0 471))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_4 1845 2183 (by decide +kernel)) (Block.ok.part holds43_5 0 471 (by decide +kernel)))

theorem holds42_6 : Block.ok 8 data42_6 :=
  Block.pass (b := (Block.add (Block.part data43_3 3208 819) (Block.part data43_4 0 1845))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_3 3208 819 (by decide +kernel)) (Block.ok.part holds43_4 0 1845 (by decide +kernel)))

theorem holds42_5 : Block.ok 8 data42_5 :=
  Block.pass (b := (Block.part data43_3 353 2855)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_3 353 2855 (by decide +kernel))

theorem holds42_4 : Block.ok 8 data42_4 :=
  Block.pass (b := (Block.add (Block.part data43_2 1863 2165) (Block.part data43_3 0 353))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_2 1863 2165 (by decide +kernel)) (Block.ok.part holds43_3 0 353 (by decide +kernel)))

theorem holds42_3 : Block.ok 8 data42_3 :=
  Block.pass (b := (Block.add (Block.part data43_1 3662 365) (Block.part data43_2 0 1863))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds43_1 3662 365 (by decide +kernel)) (Block.ok.part holds43_2 0 1863 (by decide +kernel)))

theorem holds42_2 : Block.ok 8 data42_2 :=
  Block.pass (b := (Block.part data43_1 1260 2402)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds43_1 1260 2402 (by decide +kernel))
