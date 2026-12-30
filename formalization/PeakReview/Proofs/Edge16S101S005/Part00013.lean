module

public import PeakReview.Proofs.Edge16S101S005.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,231 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_14 3285 594) (Block.part data9_15 0 2344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 3285 594 (by decide +kernel)) (Block.ok.part holds9_15 0 2344 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.part data9_14 394 2891)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_14 394 2891 (by decide +kernel))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_13 1357 2523) (Block.part data9_14 0 394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1357 2523 (by decide +kernel)) (Block.ok.part holds9_14 0 394 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_12 2335 1544) (Block.part data9_13 0 1357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2335 1544 (by decide +kernel)) (Block.ok.part holds9_13 0 1357 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_11 3460 419) (Block.part data9_12 0 2335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3460 419 (by decide +kernel)) (Block.ok.part holds9_12 0 2335 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.part data9_11 650 2810)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_11 650 2810 (by decide +kernel))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_10 1770 2109) (Block.part data9_11 0 650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1770 2109 (by decide +kernel)) (Block.ok.part holds9_11 0 650 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_9 2861 1018) (Block.part data9_10 0 1770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2861 1018 (by decide +kernel)) (Block.ok.part holds9_10 0 1770 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_8 3760 120) (Block.part data9_9 0 2861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3760 120 (by decide +kernel)) (Block.ok.part holds9_9 0 2861 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_8 542 3218)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 542 3218 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_7 1218 2661) (Block.part data9_8 0 542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1218 2661 (by decide +kernel)) (Block.ok.part holds9_8 0 542 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_6 1866 2013) (Block.part data9_7 0 1218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1866 2013 (by decide +kernel)) (Block.ok.part holds9_7 0 1218 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_5 2584 1295) (Block.part data9_6 0 1866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2584 1295 (by decide +kernel)) (Block.ok.part holds9_6 0 1866 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_4 3296 584) (Block.part data9_5 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3296 584 (by decide +kernel)) (Block.ok.part holds9_5 0 2584 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.part data9_4 104 3192)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 104 3192 (by decide +kernel))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_3 736 3143) (Block.part data9_4 0 104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 736 3143 (by decide +kernel)) (Block.ok.part holds9_4 0 104 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_2 1386 2493) (Block.part data9_3 0 736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 1386 2493 (by decide +kernel)) (Block.ok.part holds9_3 0 736 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_1 2119 1760) (Block.part data9_2 0 1386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2119 1760 (by decide +kernel)) (Block.ok.part holds9_2 0 1386 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 2950 929) (Block.part data9_1 0 2119))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 2950 929 (by decide +kernel)) (Block.ok.part holds9_1 0 2119 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 2950)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 2950 (by decide +kernel))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.part data8_22 295 3573)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_22 295 3573 (by decide +kernel))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_21 500 3368) (Block.part data8_22 0 295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_21 500 3368 (by decide +kernel)) (Block.ok.part holds8_22 0 295 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_20 839 3029) (Block.part data8_21 0 500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_20 839 3029 (by decide +kernel)) (Block.ok.part holds8_21 0 500 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_19 1387 2481) (Block.part data8_20 0 839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 1387 2481 (by decide +kernel)) (Block.ok.part holds8_20 0 839 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_18 1789 2079) (Block.part data8_19 0 1387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 1789 2079 (by decide +kernel)) (Block.ok.part holds8_19 0 1387 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_17 2169 1699) (Block.part data8_18 0 1789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2169 1699 (by decide +kernel)) (Block.ok.part holds8_18 0 1789 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_16 2570 1298) (Block.part data8_17 0 2169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 2570 1298 (by decide +kernel)) (Block.ok.part holds8_17 0 2169 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_15 3048 819) (Block.part data8_16 0 2570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 3048 819 (by decide +kernel)) (Block.ok.part holds8_16 0 2570 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_14 3505 363) (Block.part data8_15 0 3048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 3505 363 (by decide +kernel)) (Block.ok.part holds8_15 0 3048 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.part data8_14 105 3400)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_14 105 3400 (by decide +kernel))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_13 477 3391) (Block.part data8_14 0 105))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 477 3391 (by decide +kernel)) (Block.ok.part holds8_14 0 105 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_12 930 2938) (Block.part data8_13 0 477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 930 2938 (by decide +kernel)) (Block.ok.part holds8_13 0 477 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_11 1302 2566) (Block.part data8_12 0 930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1302 2566 (by decide +kernel)) (Block.ok.part holds8_12 0 930 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_10 1465 2403) (Block.part data8_11 0 1302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 1465 2403 (by decide +kernel)) (Block.ok.part holds8_11 0 1302 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_9 1354 2514) (Block.part data8_10 0 1465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 1354 2514 (by decide +kernel)) (Block.ok.part holds8_10 0 1465 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_8 1295 2573) (Block.part data8_9 0 1354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1295 2573 (by decide +kernel)) (Block.ok.part holds8_9 0 1354 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_7 1280 2587) (Block.part data8_8 0 1295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1280 2587 (by decide +kernel)) (Block.ok.part holds8_8 0 1295 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_6 1231 2637) (Block.part data8_7 0 1280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1231 2637 (by decide +kernel)) (Block.ok.part holds8_7 0 1280 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_5 1049 2819) (Block.part data8_6 0 1231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1049 2819 (by decide +kernel)) (Block.ok.part holds8_6 0 1231 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_4 822 3046) (Block.part data8_5 0 1049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 822 3046 (by decide +kernel)) (Block.ok.part holds8_5 0 1049 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 583 3285) (Block.part data8_4 0 822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 583 3285 (by decide +kernel)) (Block.ok.part holds8_4 0 822 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 422 3446) (Block.part data8_3 0 583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 422 3446 (by decide +kernel)) (Block.ok.part holds8_3 0 583 (by decide +kernel)))
