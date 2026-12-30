module

public import PeakReview.Proofs.Edge16S057.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,631 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S057
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 1862 2064) (Block.part data20_11 0 1128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1862 2064 (by decide +kernel)) (Block.ok.part holds20_11 0 1128 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 2603 1322) (Block.part data20_10 0 1862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2603 1322 (by decide +kernel)) (Block.ok.part holds20_10 0 1862 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 3221 705) (Block.part data20_9 0 2603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3221 705 (by decide +kernel)) (Block.ok.part holds20_9 0 2603 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 3668 258) (Block.part data20_8 0 3221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 3668 258 (by decide +kernel)) (Block.ok.part holds20_8 0 3221 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.part data20_7 116 3552)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_7 116 3552 (by decide +kernel))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 537 3389) (Block.part data20_7 0 116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 537 3389 (by decide +kernel)) (Block.ok.part holds20_7 0 116 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 902 3024) (Block.part data20_6 0 537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 902 3024 (by decide +kernel)) (Block.ok.part holds20_6 0 537 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 1313 2612) (Block.part data20_5 0 902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1313 2612 (by decide +kernel)) (Block.ok.part holds20_5 0 902 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 1787 2139) (Block.part data20_4 0 1313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1787 2139 (by decide +kernel)) (Block.ok.part holds20_4 0 1313 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2265 1661) (Block.part data20_3 0 1787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2265 1661 (by decide +kernel)) (Block.ok.part holds20_3 0 1787 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2761 1165) (Block.part data20_2 0 2265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2761 1165 (by decide +kernel)) (Block.ok.part holds20_2 0 2265 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3372 553) (Block.part data20_1 0 2761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3372 553 (by decide +kernel)) (Block.ok.part holds20_1 0 2761 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3372)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3372 (by decide +kernel))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_25 3634 368) data19_26)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3634 368 (by decide +kernel)) holds19_26)

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_24 3286 716) (Block.part data19_25 0 3634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3286 716 (by decide +kernel)) (Block.ok.part holds19_25 0 3634 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_23 2990 1012) (Block.part data19_24 0 3286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 2990 1012 (by decide +kernel)) (Block.ok.part holds19_24 0 3286 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_22 2764 1239) (Block.part data19_23 0 2990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 2764 1239 (by decide +kernel)) (Block.ok.part holds19_23 0 2990 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_21 2515 1487) (Block.part data19_22 0 2764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2515 1487 (by decide +kernel)) (Block.ok.part holds19_22 0 2764 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_20 2436 1566) (Block.part data19_21 0 2515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2436 1566 (by decide +kernel)) (Block.ok.part holds19_21 0 2515 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_19 2533 1469) (Block.part data19_20 0 2436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2533 1469 (by decide +kernel)) (Block.ok.part holds19_20 0 2436 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_18 2601 1401) (Block.part data19_19 0 2533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2601 1401 (by decide +kernel)) (Block.ok.part holds19_19 0 2533 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_17 2667 1336) (Block.part data19_18 0 2601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2667 1336 (by decide +kernel)) (Block.ok.part holds19_18 0 2601 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_16 2708 1294) (Block.part data19_17 0 2667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2708 1294 (by decide +kernel)) (Block.ok.part holds19_17 0 2667 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_15 2943 1059) (Block.part data19_16 0 2708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 2943 1059 (by decide +kernel)) (Block.ok.part holds19_16 0 2708 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_14 3436 566) (Block.part data19_15 0 2943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 3436 566 (by decide +kernel)) (Block.ok.part holds19_15 0 2943 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_13 3808 195) (Block.part data19_14 0 3436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3808 195 (by decide +kernel)) (Block.ok.part holds19_14 0 3436 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_12 3983 19) (Block.part data19_13 0 3808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 3983 19 (by decide +kernel)) (Block.ok.part holds19_13 0 3808 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.part data19_12 227 3756)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_12 227 3756 (by decide +kernel))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 439 3563) (Block.part data19_12 0 227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 439 3563 (by decide +kernel)) (Block.ok.part holds19_12 0 227 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 644 3358) (Block.part data19_11 0 439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 644 3358 (by decide +kernel)) (Block.ok.part holds19_11 0 439 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 630 3372) (Block.part data19_10 0 644))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 630 3372 (by decide +kernel)) (Block.ok.part holds19_10 0 644 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 529 3474) (Block.part data19_9 0 630))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 529 3474 (by decide +kernel)) (Block.ok.part holds19_9 0 630 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 577 3425) (Block.part data19_8 0 529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 577 3425 (by decide +kernel)) (Block.ok.part holds19_8 0 529 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 525 3477) (Block.part data19_7 0 577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 525 3477 (by decide +kernel)) (Block.ok.part holds19_7 0 577 (by decide +kernel)))

theorem holds18_5 : Block.ok 16 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_5 499 3503) (Block.part data19_6 0 525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 499 3503 (by decide +kernel)) (Block.ok.part holds19_6 0 525 (by decide +kernel)))

theorem holds18_4 : Block.ok 16 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_4 388 3615) (Block.part data19_5 0 499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 388 3615 (by decide +kernel)) (Block.ok.part holds19_5 0 499 (by decide +kernel)))

theorem holds18_3 : Block.ok 16 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_3 163 3839) (Block.part data19_4 0 388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 163 3839 (by decide +kernel)) (Block.ok.part holds19_4 0 388 (by decide +kernel)))

theorem holds18_2 : Block.ok 16 data18_2 :=
  Block.pass (b := (Block.add (Block.part data19_2 50 3952) (Block.part data19_3 0 163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 50 3952 (by decide +kernel)) (Block.ok.part holds19_3 0 163 (by decide +kernel)))

theorem holds18_1 : Block.ok 16 data18_1 :=
  Block.pass (b := (Block.add (Block.part data19_0 3974 28) (Block.add data19_1 (Block.part data19_2 0 50)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_0 3974 28 (by decide +kernel)) (Block.ok.add holds19_1 (Block.ok.part holds19_2 0 50 (by decide +kernel))))

theorem holds18_0 : Block.ok 16 data18_0 :=
  Block.pass (b := (Block.part data19_0 0 3974)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_0 0 3974 (by decide +kernel))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_25 3480 509) data18_26)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 3480 509 (by decide +kernel)) holds18_26)

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_24 2989 1000) (Block.part data18_25 0 3480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 2989 1000 (by decide +kernel)) (Block.ok.part holds18_25 0 3480 (by decide +kernel)))
