module

public import PeakReview.Proofs.Edge16S107S006.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,760 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_13 3152 718) (Block.part data8_14 0 2198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 3152 718 (by decide +kernel)) (Block.ok.part holds8_14 0 2198 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.part data8_13 253 2899)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_13 253 2899 (by decide +kernel))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_12 1275 2595) (Block.part data8_13 0 253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 1275 2595 (by decide +kernel)) (Block.ok.part holds8_13 0 253 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_11 2284 1586) (Block.part data8_12 0 1275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2284 1586 (by decide +kernel)) (Block.ok.part holds8_12 0 1275 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_10 3181 689) (Block.part data8_11 0 2284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 3181 689 (by decide +kernel)) (Block.ok.part holds8_11 0 2284 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.part data8_10 437 2744)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_10 437 2744 (by decide +kernel))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_9 1693 2178) (Block.part data8_10 0 437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1693 2178 (by decide +kernel)) (Block.ok.part holds8_10 0 437 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_8 2774 1096) (Block.part data8_9 0 1693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 2774 1096 (by decide +kernel)) (Block.ok.part holds8_9 0 1693 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_7 3702 168) (Block.part data8_8 0 2774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3702 168 (by decide +kernel)) (Block.ok.part holds8_8 0 2774 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.part data8_7 655 3047)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_7 655 3047 (by decide +kernel))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_6 1464 2406) (Block.part data8_7 0 655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1464 2406 (by decide +kernel)) (Block.ok.part holds8_7 0 655 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_5 2400 1470) (Block.part data8_6 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2400 1470 (by decide +kernel)) (Block.ok.part holds8_6 0 1464 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_4 3225 645) (Block.part data8_5 0 2400))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 3225 645 (by decide +kernel)) (Block.ok.part holds8_5 0 2400 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.part data8_4 256 2969)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_4 256 2969 (by decide +kernel))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 1234 2636) (Block.part data8_4 0 256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 1234 2636 (by decide +kernel)) (Block.ok.part holds8_4 0 256 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_2 2469 1401) (Block.part data8_3 0 1234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2469 1401 (by decide +kernel)) (Block.ok.part holds8_3 0 1234 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 3822 48) (Block.part data8_2 0 2469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3822 48 (by decide +kernel)) (Block.ok.part holds8_2 0 2469 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 1175 2647)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1175 2647 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2443 1427) (Block.part data8_1 0 1175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2443 1427 (by decide +kernel)) (Block.ok.part holds8_1 0 1175 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2443)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2443 (by decide +kernel))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.part data7_25 237 3655)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_25 237 3655 (by decide +kernel))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_24 425 3466) (Block.part data7_25 0 237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 425 3466 (by decide +kernel)) (Block.ok.part holds7_25 0 237 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_23 520 3371) (Block.part data7_24 0 425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 520 3371 (by decide +kernel)) (Block.ok.part holds7_24 0 425 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_22 485 3406) (Block.part data7_23 0 520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 485 3406 (by decide +kernel)) (Block.ok.part holds7_23 0 520 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_21 423 3468) (Block.part data7_22 0 485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 423 3468 (by decide +kernel)) (Block.ok.part holds7_22 0 485 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_20 358 3533) (Block.part data7_21 0 423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 358 3533 (by decide +kernel)) (Block.ok.part holds7_21 0 423 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_19 337 3554) (Block.part data7_20 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 337 3554 (by decide +kernel)) (Block.ok.part holds7_20 0 358 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_18 414 3477) (Block.part data7_19 0 337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 414 3477 (by decide +kernel)) (Block.ok.part holds7_19 0 337 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_17 448 3443) (Block.part data7_18 0 414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 448 3443 (by decide +kernel)) (Block.ok.part holds7_18 0 414 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_16 557 3334) (Block.part data7_17 0 448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 557 3334 (by decide +kernel)) (Block.ok.part holds7_17 0 448 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_15 810 3081) (Block.part data7_16 0 557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 810 3081 (by decide +kernel)) (Block.ok.part holds7_16 0 557 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_14 1048 2843) (Block.part data7_15 0 810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 1048 2843 (by decide +kernel)) (Block.ok.part holds7_15 0 810 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_13 1356 2535) (Block.part data7_14 0 1048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 1356 2535 (by decide +kernel)) (Block.ok.part holds7_14 0 1048 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_12 1468 2423) (Block.part data7_13 0 1356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 1468 2423 (by decide +kernel)) (Block.ok.part holds7_13 0 1356 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_11 1565 2326) (Block.part data7_12 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1565 2326 (by decide +kernel)) (Block.ok.part holds7_12 0 1468 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_10 1627 2264) (Block.part data7_11 0 1565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 1627 2264 (by decide +kernel)) (Block.ok.part holds7_11 0 1565 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_9 1586 2305) (Block.part data7_10 0 1627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 1586 2305 (by decide +kernel)) (Block.ok.part holds7_10 0 1627 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_8 1609 2282) (Block.part data7_9 0 1586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 1609 2282 (by decide +kernel)) (Block.ok.part holds7_9 0 1586 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_7 1649 2242) (Block.part data7_8 0 1609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1649 2242 (by decide +kernel)) (Block.ok.part holds7_8 0 1609 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_6 1713 2178) (Block.part data7_7 0 1649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 1713 2178 (by decide +kernel)) (Block.ok.part holds7_7 0 1649 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 1788 2103) (Block.part data7_6 0 1713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 1788 2103 (by decide +kernel)) (Block.ok.part holds7_6 0 1713 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 2054 1837) (Block.part data7_5 0 1788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2054 1837 (by decide +kernel)) (Block.ok.part holds7_5 0 1788 (by decide +kernel)))
