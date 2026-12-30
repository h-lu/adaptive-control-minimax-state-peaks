module

public import PeakReview.Proofs.Edge16S051.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,611 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_49 : Block.ok 16 data21_49 :=
  Block.pass (b := (Block.add (Block.part data22_45 870 3110) (Block.part data22_46 0 760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_45 870 3110 (by decide +kernel)) (Block.ok.part holds22_46 0 760 (by decide +kernel)))

theorem holds21_48 : Block.ok 16 data21_48 :=
  Block.pass (b := (Block.add (Block.part data22_44 1056 2923) (Block.part data22_45 0 870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_44 1056 2923 (by decide +kernel)) (Block.ok.part holds22_45 0 870 (by decide +kernel)))

theorem holds21_47 : Block.ok 16 data21_47 :=
  Block.pass (b := (Block.add (Block.part data22_43 1254 2726) (Block.part data22_44 0 1056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_43 1254 2726 (by decide +kernel)) (Block.ok.part holds22_44 0 1056 (by decide +kernel)))

theorem holds21_46 : Block.ok 16 data21_46 :=
  Block.pass (b := (Block.add (Block.part data22_42 1504 2476) (Block.part data22_43 0 1254))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_42 1504 2476 (by decide +kernel)) (Block.ok.part holds22_43 0 1254 (by decide +kernel)))

theorem holds21_45 : Block.ok 16 data21_45 :=
  Block.pass (b := (Block.add (Block.part data22_41 1688 2292) (Block.part data22_42 0 1504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_41 1688 2292 (by decide +kernel)) (Block.ok.part holds22_42 0 1504 (by decide +kernel)))

theorem holds21_44 : Block.ok 16 data21_44 :=
  Block.pass (b := (Block.add (Block.part data22_40 1844 2136) (Block.part data22_41 0 1688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_40 1844 2136 (by decide +kernel)) (Block.ok.part holds22_41 0 1688 (by decide +kernel)))

theorem holds21_43 : Block.ok 16 data21_43 :=
  Block.pass (b := (Block.add (Block.part data22_39 2125 1854) (Block.part data22_40 0 1844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_39 2125 1854 (by decide +kernel)) (Block.ok.part holds22_40 0 1844 (by decide +kernel)))

theorem holds21_42 : Block.ok 16 data21_42 :=
  Block.pass (b := (Block.add (Block.part data22_38 2636 1344) (Block.part data22_39 0 2125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_38 2636 1344 (by decide +kernel)) (Block.ok.part holds22_39 0 2125 (by decide +kernel)))

theorem holds21_41 : Block.ok 16 data21_41 :=
  Block.pass (b := (Block.add (Block.part data22_37 3171 809) (Block.part data22_38 0 2636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_37 3171 809 (by decide +kernel)) (Block.ok.part holds22_38 0 2636 (by decide +kernel)))

theorem holds21_40 : Block.ok 16 data21_40 :=
  Block.pass (b := (Block.add (Block.part data22_36 3699 281) (Block.part data22_37 0 3171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_36 3699 281 (by decide +kernel)) (Block.ok.part holds22_37 0 3171 (by decide +kernel)))

theorem holds21_39 : Block.ok 16 data21_39 :=
  Block.pass (b := (Block.part data22_36 298 3401)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_36 298 3401 (by decide +kernel))

theorem holds21_38 : Block.ok 16 data21_38 :=
  Block.pass (b := (Block.add (Block.part data22_35 864 3115) (Block.part data22_36 0 298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_35 864 3115 (by decide +kernel)) (Block.ok.part holds22_36 0 298 (by decide +kernel)))

theorem holds21_37 : Block.ok 16 data21_37 :=
  Block.pass (b := (Block.add (Block.part data22_34 1455 2525) (Block.part data22_35 0 864))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_34 1455 2525 (by decide +kernel)) (Block.ok.part holds22_35 0 864 (by decide +kernel)))

theorem holds21_36 : Block.ok 16 data21_36 :=
  Block.pass (b := (Block.add (Block.part data22_33 1948 2032) (Block.part data22_34 0 1455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_33 1948 2032 (by decide +kernel)) (Block.ok.part holds22_34 0 1455 (by decide +kernel)))

theorem holds21_35 : Block.ok 16 data21_35 :=
  Block.pass (b := (Block.add (Block.part data22_32 2445 1535) (Block.part data22_33 0 1948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_32 2445 1535 (by decide +kernel)) (Block.ok.part holds22_33 0 1948 (by decide +kernel)))

theorem holds21_34 : Block.ok 16 data21_34 :=
  Block.pass (b := (Block.add (Block.part data22_31 2967 1013) (Block.part data22_32 0 2445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_31 2967 1013 (by decide +kernel)) (Block.ok.part holds22_32 0 2445 (by decide +kernel)))

theorem holds21_33 : Block.ok 16 data21_33 :=
  Block.pass (b := (Block.add (Block.part data22_30 3496 483) (Block.part data22_31 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_30 3496 483 (by decide +kernel)) (Block.ok.part holds22_31 0 2967 (by decide +kernel)))

theorem holds21_32 : Block.ok 16 data21_32 :=
  Block.pass (b := (Block.part data22_30 32 3464)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_30 32 3464 (by decide +kernel))

theorem holds21_31 : Block.ok 16 data21_31 :=
  Block.pass (b := (Block.add (Block.part data22_29 496 3484) (Block.part data22_30 0 32))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_29 496 3484 (by decide +kernel)) (Block.ok.part holds22_30 0 32 (by decide +kernel)))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.add (Block.part data22_28 931 3049) (Block.part data22_29 0 496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_28 931 3049 (by decide +kernel)) (Block.ok.part holds22_29 0 496 (by decide +kernel)))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_27 1307 2673) (Block.part data22_28 0 931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 1307 2673 (by decide +kernel)) (Block.ok.part holds22_28 0 931 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_26 1597 2382) (Block.part data22_27 0 1307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1597 2382 (by decide +kernel)) (Block.ok.part holds22_27 0 1307 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_25 1914 2066) (Block.part data22_26 0 1597))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 1914 2066 (by decide +kernel)) (Block.ok.part holds22_26 0 1597 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_24 2202 1778) (Block.part data22_25 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 2202 1778 (by decide +kernel)) (Block.ok.part holds22_25 0 1914 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_23 2523 1457) (Block.part data22_24 0 2202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 2523 1457 (by decide +kernel)) (Block.ok.part holds22_24 0 2202 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_22 2728 1251) (Block.part data22_23 0 2523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 2728 1251 (by decide +kernel)) (Block.ok.part holds22_23 0 2523 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_21 3002 978) (Block.part data22_22 0 2728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 3002 978 (by decide +kernel)) (Block.ok.part holds22_22 0 2728 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_20 3316 664) (Block.part data22_21 0 3002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3316 664 (by decide +kernel)) (Block.ok.part holds22_21 0 3002 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_19 3631 349) (Block.part data22_20 0 3316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 3631 349 (by decide +kernel)) (Block.ok.part holds22_20 0 3316 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.part data22_19 110 3521)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_19 110 3521 (by decide +kernel))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_18 524 3456) (Block.part data22_19 0 110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 524 3456 (by decide +kernel)) (Block.ok.part holds22_19 0 110 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_17 915 3064) (Block.part data22_18 0 524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 915 3064 (by decide +kernel)) (Block.ok.part holds22_18 0 524 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_16 1145 2835) (Block.part data22_17 0 915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 1145 2835 (by decide +kernel)) (Block.ok.part holds22_17 0 915 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_15 1521 2459) (Block.part data22_16 0 1145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1521 2459 (by decide +kernel)) (Block.ok.part holds22_16 0 1145 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_14 1858 2122) (Block.part data22_15 0 1521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1858 2122 (by decide +kernel)) (Block.ok.part holds22_15 0 1521 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_13 2095 1884) (Block.part data22_14 0 1858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 2095 1884 (by decide +kernel)) (Block.ok.part holds22_14 0 1858 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_12 2339 1641) (Block.part data22_13 0 2095))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2339 1641 (by decide +kernel)) (Block.ok.part holds22_13 0 2095 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_11 2591 1389) (Block.part data22_12 0 2339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2591 1389 (by decide +kernel)) (Block.ok.part holds22_12 0 2339 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_10 2884 1096) (Block.part data22_11 0 2591))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2884 1096 (by decide +kernel)) (Block.ok.part holds22_11 0 2591 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_9 3149 831) (Block.part data22_10 0 2884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 3149 831 (by decide +kernel)) (Block.ok.part holds22_10 0 2884 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_8 3420 559) (Block.part data22_9 0 3149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3420 559 (by decide +kernel)) (Block.ok.part holds22_9 0 3149 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 3622 358) (Block.part data22_8 0 3420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3622 358 (by decide +kernel)) (Block.ok.part holds22_8 0 3420 (by decide +kernel)))
