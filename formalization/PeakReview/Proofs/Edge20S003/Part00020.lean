module

public import PeakReview.Proofs.Edge20S003.Part00013

/-! Terminal root 20. The kernel checks every transition on 167,414 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.part data20_11 707 3151)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_11 707 3151 (by decide +kernel))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_10 1491 2487) (Block.part data20_11 0 707))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1491 2487 (by decide +kernel)) (Block.ok.part holds20_11 0 707 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_9 2307 1670) (Block.part data20_10 0 1491))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2307 1670 (by decide +kernel)) (Block.ok.part holds20_10 0 1491 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_8 3009 968) (Block.part data20_9 0 2307))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3009 968 (by decide +kernel)) (Block.ok.part holds20_9 0 2307 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_7 3616 362) (Block.part data20_8 0 3009))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 3616 362 (by decide +kernel)) (Block.ok.part holds20_8 0 3009 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.part data20_7 134 3482)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_7 134 3482 (by decide +kernel))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 680 3297) (Block.part data20_7 0 134))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 680 3297 (by decide +kernel)) (Block.ok.part holds20_7 0 134 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 1170 2808) (Block.part data20_6 0 680))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1170 2808 (by decide +kernel)) (Block.ok.part holds20_6 0 680 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 1774 2203) (Block.part data20_5 0 1170))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1774 2203 (by decide +kernel)) (Block.ok.part holds20_5 0 1170 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_3 2509 1468) (Block.part data20_4 0 1774))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2509 1468 (by decide +kernel)) (Block.ok.part holds20_4 0 1774 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 3395 583) (Block.part data20_3 0 2509))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3395 583 (by decide +kernel)) (Block.ok.part holds20_3 0 2509 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.part data20_2 439 2956)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_2 439 2956 (by decide +kernel))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 1507 2470) (Block.part data20_2 0 439))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 1507 2470 (by decide +kernel)) (Block.ok.part holds20_2 0 439 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2661 1316) (Block.part data20_1 0 1507))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2661 1316 (by decide +kernel)) (Block.ok.part holds20_1 0 1507 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2661)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2661 (by decide +kernel))

theorem holds18_28 : Block.ok 20 data18_28 :=
  Block.pass (b := (Block.part data19_24 367 3662)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_24 367 3662 (by decide +kernel))

theorem holds18_27 : Block.ok 20 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_23 694 3335) (Block.part data19_24 0 367))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 694 3335 (by decide +kernel)) (Block.ok.part holds19_24 0 367 (by decide +kernel)))

theorem holds18_26 : Block.ok 20 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_22 1177 2852) (Block.part data19_23 0 694))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 1177 2852 (by decide +kernel)) (Block.ok.part holds19_23 0 694 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_21 1448 2581) (Block.part data19_22 0 1177))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1448 2581 (by decide +kernel)) (Block.ok.part holds19_22 0 1177 (by decide +kernel)))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_20 1647 2381) (Block.part data19_21 0 1448))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 1647 2381 (by decide +kernel)) (Block.ok.part holds19_21 0 1448 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_19 2042 1987) (Block.part data19_20 0 1647))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2042 1987 (by decide +kernel)) (Block.ok.part holds19_20 0 1647 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_18 2445 1584) (Block.part data19_19 0 2042))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2445 1584 (by decide +kernel)) (Block.ok.part holds19_19 0 2042 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_17 2736 1293) (Block.part data19_18 0 2445))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2736 1293 (by decide +kernel)) (Block.ok.part holds19_18 0 2445 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_16 3091 938) (Block.part data19_17 0 2736))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 3091 938 (by decide +kernel)) (Block.ok.part holds19_17 0 2736 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_15 3476 552) (Block.part data19_16 0 3091))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 3476 552 (by decide +kernel)) (Block.ok.part holds19_16 0 3091 (by decide +kernel)))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_14 3970 59) (Block.part data19_15 0 3476))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3970 59 (by decide +kernel)) (Block.ok.part holds19_15 0 3476 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.part data19_14 717 3253)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_14 717 3253 (by decide +kernel))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_13 1730 2299) (Block.part data19_14 0 717))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1730 2299 (by decide +kernel)) (Block.ok.part holds19_14 0 717 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_12 2667 1362) (Block.part data19_13 0 1730))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 2667 1362 (by decide +kernel)) (Block.ok.part holds19_13 0 1730 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_11 3417 612) (Block.part data19_12 0 2667))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 3417 612 (by decide +kernel)) (Block.ok.part holds19_12 0 2667 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_10 4011 17) (Block.part data19_11 0 3417))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 4011 17 (by decide +kernel)) (Block.ok.part holds19_11 0 3417 (by decide +kernel)))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.part data19_10 442 3569)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_10 442 3569 (by decide +kernel))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_9 737 3292) (Block.part data19_10 0 442))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 737 3292 (by decide +kernel)) (Block.ok.part holds19_10 0 442 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_8 1125 2904) (Block.part data19_9 0 737))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 1125 2904 (by decide +kernel)) (Block.ok.part holds19_9 0 737 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_7 1408 2621) (Block.part data19_8 0 1125))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 1408 2621 (by decide +kernel)) (Block.ok.part holds19_8 0 1125 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_6 1771 2258) (Block.part data19_7 0 1408))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 1771 2258 (by decide +kernel)) (Block.ok.part holds19_7 0 1408 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_5 2321 1707) (Block.part data19_6 0 1771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 2321 1707 (by decide +kernel)) (Block.ok.part holds19_6 0 1771 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_4 3014 1015) (Block.part data19_5 0 2321))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3014 1015 (by decide +kernel)) (Block.ok.part holds19_5 0 2321 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_3 3858 171) (Block.part data19_4 0 3014))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3858 171 (by decide +kernel)) (Block.ok.part holds19_4 0 3014 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.part data19_3 807 3051)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_3 807 3051 (by decide +kernel))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 1611 2418) (Block.part data19_3 0 807))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 1611 2418 (by decide +kernel)) (Block.ok.part holds19_3 0 807 (by decide +kernel)))

theorem holds18_2 : Block.ok 20 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_1 2347 1682) (Block.part data19_2 0 1611))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_1 2347 1682 (by decide +kernel)) (Block.ok.part holds19_2 0 1611 (by decide +kernel)))
