module

public import PeakReview.Proofs.Edge16S109.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,677 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S109
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2272)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2272 (by decide +kernel))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.part data23_7 995 2592)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_7 995 2592 (by decide +kernel))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 1952 1634) (Block.part data23_7 0 995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 1952 1634 (by decide +kernel)) (Block.ok.part holds23_7 0 995 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 2708 878) (Block.part data23_6 0 1952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2708 878 (by decide +kernel)) (Block.ok.part holds23_6 0 1952 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 3150 436) (Block.part data23_5 0 2708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3150 436 (by decide +kernel)) (Block.ok.part holds23_5 0 2708 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.add (Block.part data23_3 3467 119) (Block.part data23_4 0 3150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 3467 119 (by decide +kernel)) (Block.ok.part holds23_4 0 3150 (by decide +kernel)))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.part data23_3 236 3231)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_3 236 3231 (by decide +kernel))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 1059 2527) (Block.part data23_3 0 236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1059 2527 (by decide +kernel)) (Block.ok.part holds23_3 0 236 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 1564 2022) (Block.part data23_2 0 1059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 1564 2022 (by decide +kernel)) (Block.ok.part holds23_2 0 1059 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 2499 1087) (Block.part data23_1 0 1564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 2499 1087 (by decide +kernel)) (Block.ok.part holds23_1 0 1564 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 2499)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 2499 (by decide +kernel))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.part data22_9 2170 1710)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_9 2170 1710 (by decide +kernel))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.part data22_9 280 1890)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_9 280 1890 (by decide +kernel))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_8 2016 1864) (Block.part data22_9 0 280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 2016 1864 (by decide +kernel)) (Block.ok.part holds22_9 0 280 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_7 3704 176) (Block.part data22_8 0 2016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3704 176 (by decide +kernel)) (Block.ok.part holds22_8 0 2016 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.part data22_7 1471 2233)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 1471 2233 (by decide +kernel))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_6 3132 747) (Block.part data22_7 0 1471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3132 747 (by decide +kernel)) (Block.ok.part holds22_7 0 1471 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.part data22_6 599 2533)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 599 2533 (by decide +kernel))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_5 1937 1943) (Block.part data22_6 0 599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1937 1943 (by decide +kernel)) (Block.ok.part holds22_6 0 599 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_4 3400 480) (Block.part data22_5 0 1937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3400 480 (by decide +kernel)) (Block.ok.part holds22_5 0 1937 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.part data22_4 999 2401)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 999 2401 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_3 2762 1117) (Block.part data22_4 0 999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2762 1117 (by decide +kernel)) (Block.ok.part holds22_4 0 999 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.part data22_3 464 2298)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 464 2298 (by decide +kernel))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 1914 1966) (Block.part data22_3 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1914 1966 (by decide +kernel)) (Block.ok.part holds22_3 0 464 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3539 341) (Block.part data22_2 0 1914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3539 341 (by decide +kernel)) (Block.ok.part holds22_2 0 1914 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 1209 2330)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 1209 2330 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2610 1269) (Block.part data22_1 0 1209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2610 1269 (by decide +kernel)) (Block.ok.part holds22_1 0 1209 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2610)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2610 (by decide +kernel))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.part data21_16 1532 2350)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_16 1532 2350 (by decide +kernel))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_15 3016 865) (Block.part data21_16 0 1532))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3016 865 (by decide +kernel)) (Block.ok.part holds21_16 0 1532 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.part data21_15 523 2493)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 523 2493 (by decide +kernel))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_14 1843 2038) (Block.part data21_15 0 523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1843 2038 (by decide +kernel)) (Block.ok.part holds21_15 0 523 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_13 3039 842) (Block.part data21_14 0 1843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3039 842 (by decide +kernel)) (Block.ok.part holds21_14 0 1843 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.part data21_13 417 2622)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_13 417 2622 (by decide +kernel))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_12 1621 2260) (Block.part data21_13 0 417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1621 2260 (by decide +kernel)) (Block.ok.part holds21_13 0 417 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_11 2757 1124) (Block.part data21_12 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2757 1124 (by decide +kernel)) (Block.ok.part holds21_12 0 1621 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.part data21_11 12 2745)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_11 12 2745 (by decide +kernel))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_10 1107 2774) (Block.part data21_11 0 12))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 1107 2774 (by decide +kernel)) (Block.ok.part holds21_11 0 12 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 2136 1745) (Block.part data21_10 0 1107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2136 1745 (by decide +kernel)) (Block.ok.part holds21_10 0 1107 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_8 3157 725) (Block.part data21_9 0 2136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3157 725 (by decide +kernel)) (Block.ok.part holds21_9 0 2136 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.part data21_8 374 2783)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 374 2783 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 1520 2361) (Block.part data21_8 0 374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1520 2361 (by decide +kernel)) (Block.ok.part holds21_8 0 374 (by decide +kernel)))
