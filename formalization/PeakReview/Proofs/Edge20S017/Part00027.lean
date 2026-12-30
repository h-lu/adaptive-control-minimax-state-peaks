module

public import PeakReview.Proofs.Edge20S017.Part00020

/-! Terminal root 20. The kernel checks every transition on 167,672 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_48 : Block.ok 20 data19_48 :=
  Block.pass (b := (Block.part data20_41 943 2567)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_41 943 2567 (by decide +kernel))

theorem holds19_47 : Block.ok 20 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_40 2141 1805) (Block.part data20_41 0 943))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 2141 1805 (by decide +kernel)) (Block.ok.part holds20_41 0 943 (by decide +kernel)))

theorem holds19_46 : Block.ok 20 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_39 3312 634) (Block.part data20_40 0 2141))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 3312 634 (by decide +kernel)) (Block.ok.part holds20_40 0 2141 (by decide +kernel)))

theorem holds19_45 : Block.ok 20 data19_45 :=
  Block.pass (b := (Block.part data20_39 562 2750)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_39 562 2750 (by decide +kernel))

theorem holds19_44 : Block.ok 20 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_38 1945 2001) (Block.part data20_39 0 562))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 1945 2001 (by decide +kernel)) (Block.ok.part holds20_39 0 562 (by decide +kernel)))

theorem holds19_43 : Block.ok 20 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_37 3327 619) (Block.part data20_38 0 1945))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 3327 619 (by decide +kernel)) (Block.ok.part holds20_38 0 1945 (by decide +kernel)))

theorem holds19_42 : Block.ok 20 data19_42 :=
  Block.pass (b := (Block.part data20_37 681 2646)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_37 681 2646 (by decide +kernel))

theorem holds19_41 : Block.ok 20 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_36 2095 1851) (Block.part data20_37 0 681))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 2095 1851 (by decide +kernel)) (Block.ok.part holds20_37 0 681 (by decide +kernel)))

theorem holds19_40 : Block.ok 20 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_35 3517 429) (Block.part data20_36 0 2095))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 3517 429 (by decide +kernel)) (Block.ok.part holds20_36 0 2095 (by decide +kernel)))

theorem holds19_39 : Block.ok 20 data19_39 :=
  Block.pass (b := (Block.part data20_35 531 2986)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_35 531 2986 (by decide +kernel))

theorem holds19_38 : Block.ok 20 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_34 1321 2625) (Block.part data20_35 0 531))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 1321 2625 (by decide +kernel)) (Block.ok.part holds20_35 0 531 (by decide +kernel)))

theorem holds19_37 : Block.ok 20 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_33 2062 1884) (Block.part data20_34 0 1321))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 2062 1884 (by decide +kernel)) (Block.ok.part holds20_34 0 1321 (by decide +kernel)))

theorem holds19_36 : Block.ok 20 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_32 2784 1162) (Block.part data20_33 0 2062))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 2784 1162 (by decide +kernel)) (Block.ok.part holds20_33 0 2062 (by decide +kernel)))

theorem holds19_35 : Block.ok 20 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_31 3502 444) (Block.part data20_32 0 2784))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 3502 444 (by decide +kernel)) (Block.ok.part holds20_32 0 2784 (by decide +kernel)))

theorem holds19_34 : Block.ok 20 data19_34 :=
  Block.pass (b := (Block.part data20_31 279 3223)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_31 279 3223 (by decide +kernel))

theorem holds19_33 : Block.ok 20 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_30 839 3107) (Block.part data20_31 0 279))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 839 3107 (by decide +kernel)) (Block.ok.part holds20_31 0 279 (by decide +kernel)))

theorem holds19_32 : Block.ok 20 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_29 1409 2537) (Block.part data20_30 0 839))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 1409 2537 (by decide +kernel)) (Block.ok.part holds20_30 0 839 (by decide +kernel)))

theorem holds19_31 : Block.ok 20 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_28 1909 2037) (Block.part data20_29 0 1409))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 1909 2037 (by decide +kernel)) (Block.ok.part holds20_29 0 1409 (by decide +kernel)))

theorem holds19_30 : Block.ok 20 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_27 2284 1662) (Block.part data20_28 0 1909))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 2284 1662 (by decide +kernel)) (Block.ok.part holds20_28 0 1909 (by decide +kernel)))

theorem holds19_29 : Block.ok 20 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_26 2589 1357) (Block.part data20_27 0 2284))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 2589 1357 (by decide +kernel)) (Block.ok.part holds20_27 0 2284 (by decide +kernel)))

theorem holds19_28 : Block.ok 20 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_25 2934 1012) (Block.part data20_26 0 2589))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 2934 1012 (by decide +kernel)) (Block.ok.part holds20_26 0 2589 (by decide +kernel)))

theorem holds19_27 : Block.ok 20 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_24 3303 643) (Block.part data20_25 0 2934))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 3303 643 (by decide +kernel)) (Block.ok.part holds20_25 0 2934 (by decide +kernel)))

theorem holds19_26 : Block.ok 20 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_23 3631 315) (Block.part data20_24 0 3303))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3631 315 (by decide +kernel)) (Block.ok.part holds20_24 0 3303 (by decide +kernel)))

theorem holds19_25 : Block.ok 20 data19_25 :=
  Block.pass (b := (Block.part data20_23 59 3572)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_23 59 3572 (by decide +kernel))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_22 470 3476) (Block.part data20_23 0 59))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 470 3476 (by decide +kernel)) (Block.ok.part holds20_23 0 59 (by decide +kernel)))

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_21 857 3089) (Block.part data20_22 0 470))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 857 3089 (by decide +kernel)) (Block.ok.part holds20_22 0 470 (by decide +kernel)))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_20 1124 2822) (Block.part data20_21 0 857))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 1124 2822 (by decide +kernel)) (Block.ok.part holds20_21 0 857 (by decide +kernel)))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_19 1399 2547) (Block.part data20_20 0 1124))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 1399 2547 (by decide +kernel)) (Block.ok.part holds20_20 0 1124 (by decide +kernel)))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_18 1899 2047) (Block.part data20_19 0 1399))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 1899 2047 (by decide +kernel)) (Block.ok.part holds20_19 0 1399 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_17 2188 1758) (Block.part data20_18 0 1899))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 2188 1758 (by decide +kernel)) (Block.ok.part holds20_18 0 1899 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_16 2332 1614) (Block.part data20_17 0 2188))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2332 1614 (by decide +kernel)) (Block.ok.part holds20_17 0 2188 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_15 2403 1543) (Block.part data20_16 0 2332))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2403 1543 (by decide +kernel)) (Block.ok.part holds20_16 0 2332 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_14 2386 1560) (Block.part data20_15 0 2403))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2386 1560 (by decide +kernel)) (Block.ok.part holds20_15 0 2403 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 2468 1478) (Block.part data20_14 0 2386))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2468 1478 (by decide +kernel)) (Block.ok.part holds20_14 0 2386 (by decide +kernel)))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 2682 1264) (Block.part data20_13 0 2468))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2682 1264 (by decide +kernel)) (Block.ok.part holds20_13 0 2468 (by decide +kernel)))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 3049 897) (Block.part data20_12 0 2682))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3049 897 (by decide +kernel)) (Block.ok.part holds20_12 0 2682 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 3495 451) (Block.part data20_11 0 3049))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3495 451 (by decide +kernel)) (Block.ok.part holds20_11 0 3049 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 3822 124) (Block.part data20_10 0 3495))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3822 124 (by decide +kernel)) (Block.ok.part holds20_10 0 3495 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.part data20_9 344 3478)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_9 344 3478 (by decide +kernel))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 752 3194) (Block.part data20_9 0 344))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 752 3194 (by decide +kernel)) (Block.ok.part holds20_9 0 344 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 948 2998) (Block.part data20_8 0 752))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 948 2998 (by decide +kernel)) (Block.ok.part holds20_8 0 752 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 1310 2636) (Block.part data20_7 0 948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1310 2636 (by decide +kernel)) (Block.ok.part holds20_7 0 948 (by decide +kernel)))
