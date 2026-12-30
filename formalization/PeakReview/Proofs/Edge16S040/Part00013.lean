module

public import PeakReview.Proofs.Edge16S040.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,109 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S040
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_18 2774 1087) data26_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 2774 1087 (by decide +kernel)) holds26_19)

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_17 2018 1843) (Block.part data26_18 0 2774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 2018 1843 (by decide +kernel)) (Block.ok.part holds26_18 0 2774 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_16 1428 2433) (Block.part data26_17 0 2018))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 1428 2433 (by decide +kernel)) (Block.ok.part holds26_17 0 2018 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_15 845 3015) (Block.part data26_16 0 1428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 845 3015 (by decide +kernel)) (Block.ok.part holds26_16 0 1428 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_14 17 3844) (Block.part data26_15 0 845))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 17 3844 (by decide +kernel)) (Block.ok.part holds26_15 0 845 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_12 3299 562) (Block.add data26_13 (Block.part data26_14 0 17)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 3299 562 (by decide +kernel)) (Block.ok.add holds26_13 (Block.ok.part holds26_14 0 17 (by decide +kernel))))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_11 3062 799) (Block.part data26_12 0 3299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 3062 799 (by decide +kernel)) (Block.ok.part holds26_12 0 3299 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_10 3447 413) (Block.part data26_11 0 3062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 3447 413 (by decide +kernel)) (Block.ok.part holds26_11 0 3062 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.part data26_10 333 3114)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_10 333 3114 (by decide +kernel))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_9 1426 2435) (Block.part data26_10 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 1426 2435 (by decide +kernel)) (Block.ok.part holds26_10 0 333 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_8 2737 1124) (Block.part data26_9 0 1426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 2737 1124 (by decide +kernel)) (Block.ok.part holds26_9 0 1426 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.part data26_8 78 2659)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_8 78 2659 (by decide +kernel))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_7 1148 2713) (Block.part data26_8 0 78))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 1148 2713 (by decide +kernel)) (Block.ok.part holds26_8 0 78 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_6 2085 1776) (Block.part data26_7 0 1148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 2085 1776 (by decide +kernel)) (Block.ok.part holds26_7 0 1148 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_5 2925 935) (Block.part data26_6 0 2085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 2925 935 (by decide +kernel)) (Block.ok.part holds26_6 0 2085 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.part data26_5 227 2698)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_5 227 2698 (by decide +kernel))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_4 1321 2540) (Block.part data26_5 0 227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 1321 2540 (by decide +kernel)) (Block.ok.part holds26_5 0 227 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_3 2315 1546) (Block.part data26_4 0 1321))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 2315 1546 (by decide +kernel)) (Block.ok.part holds26_4 0 1321 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_2 3296 565) (Block.part data26_3 0 2315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 3296 565 (by decide +kernel)) (Block.ok.part holds26_3 0 2315 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.part data26_2 417 2879)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_2 417 2879 (by decide +kernel))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 1309 2552) (Block.part data26_2 0 417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1309 2552 (by decide +kernel)) (Block.ok.part holds26_2 0 417 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 2300 1560) (Block.part data26_1 0 1309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 2300 1560 (by decide +kernel)) (Block.ok.part holds26_1 0 1309 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 2300)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 2300 (by decide +kernel))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_21 2835 1152) data25_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 2835 1152 (by decide +kernel)) holds25_22)

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_20 1909 2079) (Block.part data25_21 0 2835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 1909 2079 (by decide +kernel)) (Block.ok.part holds25_21 0 2835 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_19 1178 2809) (Block.part data25_20 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 1178 2809 (by decide +kernel)) (Block.ok.part holds25_20 0 1909 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_18 436 3552) (Block.part data25_19 0 1178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 436 3552 (by decide +kernel)) (Block.ok.part holds25_19 0 1178 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_16 3926 62) (Block.add data25_17 (Block.part data25_18 0 436)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 3926 62 (by decide +kernel)) (Block.ok.add holds25_17 (Block.ok.part holds25_18 0 436 (by decide +kernel))))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_15 3660 327) (Block.part data25_16 0 3926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 3660 327 (by decide +kernel)) (Block.ok.part holds25_16 0 3926 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_14 3709 279) (Block.part data25_15 0 3660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 3709 279 (by decide +kernel)) (Block.ok.part holds25_15 0 3660 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.part data25_14 26 3683)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_14 26 3683 (by decide +kernel))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_13 596 3391) (Block.part data25_14 0 26))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 596 3391 (by decide +kernel)) (Block.ok.part holds25_14 0 26 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_12 1472 2516) (Block.part data25_13 0 596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 1472 2516 (by decide +kernel)) (Block.ok.part holds25_13 0 596 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_11 2286 1701) (Block.part data25_12 0 1472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 2286 1701 (by decide +kernel)) (Block.ok.part holds25_12 0 1472 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_10 2810 1178) (Block.part data25_11 0 2286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 2810 1178 (by decide +kernel)) (Block.ok.part holds25_11 0 2286 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_9 3291 696) (Block.part data25_10 0 2810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 3291 696 (by decide +kernel)) (Block.ok.part holds25_10 0 2810 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_8 3630 358) (Block.part data25_9 0 3291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 3630 358 (by decide +kernel)) (Block.ok.part holds25_9 0 3291 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_7 3951 36) (Block.part data25_8 0 3630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 3951 36 (by decide +kernel)) (Block.ok.part holds25_8 0 3630 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.part data25_7 547 3404)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_7 547 3404 (by decide +kernel))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_6 1281 2707) (Block.part data25_7 0 547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 1281 2707 (by decide +kernel)) (Block.ok.part holds25_7 0 547 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_5 1658 2329) (Block.part data25_6 0 1281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 1658 2329 (by decide +kernel)) (Block.ok.part holds25_6 0 1281 (by decide +kernel)))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_4 1798 2190) (Block.part data25_5 0 1658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1798 2190 (by decide +kernel)) (Block.ok.part holds25_5 0 1658 (by decide +kernel)))
