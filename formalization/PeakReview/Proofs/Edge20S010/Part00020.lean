module

public import PeakReview.Proofs.Edge20S010.Part00013

/-! Terminal root 20. The kernel checks every transition on 168,721 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S010
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_12 : Block.ok 20 data21_12 :=
  Block.pass (b := (Block.part data22_9 570 3160)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_9 570 3160 (by decide +kernel))

theorem holds21_11 : Block.ok 20 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 1710 2227) (Block.part data22_9 0 570))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1710 2227 (by decide +kernel)) (Block.ok.part holds22_9 0 570 (by decide +kernel)))

theorem holds21_10 : Block.ok 20 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_7 2711 1226) (Block.part data22_8 0 1710))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2711 1226 (by decide +kernel)) (Block.ok.part holds22_8 0 1710 (by decide +kernel)))

theorem holds21_9 : Block.ok 20 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_6 3455 482) (Block.part data22_7 0 2711))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 3455 482 (by decide +kernel)) (Block.ok.part holds22_7 0 2711 (by decide +kernel)))

theorem holds21_8 : Block.ok 20 data21_8 :=
  Block.pass (b := (Block.part data22_6 538 2917)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_6 538 2917 (by decide +kernel))

theorem holds21_7 : Block.ok 20 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 1655 2283) (Block.part data22_6 0 538))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 1655 2283 (by decide +kernel)) (Block.ok.part holds22_6 0 538 (by decide +kernel)))

theorem holds21_6 : Block.ok 20 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 2612 1325) (Block.part data22_5 0 1655))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2612 1325 (by decide +kernel)) (Block.ok.part holds22_5 0 1655 (by decide +kernel)))

theorem holds21_5 : Block.ok 20 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 3357 580) (Block.part data22_4 0 2612))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 3357 580 (by decide +kernel)) (Block.ok.part holds22_4 0 2612 (by decide +kernel)))

theorem holds21_4 : Block.ok 20 data21_4 :=
  Block.pass (b := (Block.part data22_3 226 3131)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 226 3131 (by decide +kernel))

theorem holds21_3 : Block.ok 20 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 881 3056) (Block.part data22_3 0 226))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 881 3056 (by decide +kernel)) (Block.ok.part holds22_3 0 226 (by decide +kernel)))

theorem holds21_2 : Block.ok 20 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1718 2219) (Block.part data22_2 0 881))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1718 2219 (by decide +kernel)) (Block.ok.part holds22_2 0 881 (by decide +kernel)))

theorem holds21_1 : Block.ok 20 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2849 1088) (Block.part data22_1 0 1718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2849 1088 (by decide +kernel)) (Block.ok.part holds22_1 0 1718 (by decide +kernel)))

theorem holds21_0 : Block.ok 20 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2849)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2849 (by decide +kernel))

theorem holds20_29 : Block.ok 20 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_24 3776 242) data21_25)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 3776 242 (by decide +kernel)) holds21_25)

theorem holds20_28 : Block.ok 20 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_23 3741 277) (Block.part data21_24 0 3776))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 3741 277 (by decide +kernel)) (Block.ok.part holds21_24 0 3776 (by decide +kernel)))

theorem holds20_27 : Block.ok 20 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_22 3761 257) (Block.part data21_23 0 3741))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3761 257 (by decide +kernel)) (Block.ok.part holds21_23 0 3741 (by decide +kernel)))

theorem holds20_26 : Block.ok 20 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_21 3826 192) (Block.part data21_22 0 3761))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 3826 192 (by decide +kernel)) (Block.ok.part holds21_22 0 3761 (by decide +kernel)))

theorem holds20_25 : Block.ok 20 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_20 4003 16) (Block.part data21_21 0 3826))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 4003 16 (by decide +kernel)) (Block.ok.part holds21_21 0 3826 (by decide +kernel)))

theorem holds20_24 : Block.ok 20 data20_24 :=
  Block.pass (b := (Block.part data21_20 40 3963)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_20 40 3963 (by decide +kernel))

theorem holds20_23 : Block.ok 20 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_19 273 3745) (Block.part data21_20 0 40))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 273 3745 (by decide +kernel)) (Block.ok.part holds21_20 0 40 (by decide +kernel)))

theorem holds20_22 : Block.ok 20 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_18 358 3660) (Block.part data21_19 0 273))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 358 3660 (by decide +kernel)) (Block.ok.part holds21_19 0 273 (by decide +kernel)))

theorem holds20_21 : Block.ok 20 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_17 467 3551) (Block.part data21_18 0 358))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 467 3551 (by decide +kernel)) (Block.ok.part holds21_18 0 358 (by decide +kernel)))

theorem holds20_20 : Block.ok 20 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_16 731 3287) (Block.part data21_17 0 467))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 731 3287 (by decide +kernel)) (Block.ok.part holds21_17 0 467 (by decide +kernel)))

theorem holds20_19 : Block.ok 20 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_15 847 3172) (Block.part data21_16 0 731))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 847 3172 (by decide +kernel)) (Block.ok.part holds21_16 0 731 (by decide +kernel)))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_14 1096 2922) (Block.part data21_15 0 847))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1096 2922 (by decide +kernel)) (Block.ok.part holds21_15 0 847 (by decide +kernel)))

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_13 1478 2540) (Block.part data21_14 0 1096))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 1478 2540 (by decide +kernel)) (Block.ok.part holds21_14 0 1096 (by decide +kernel)))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_12 1904 2114) (Block.part data21_13 0 1478))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1904 2114 (by decide +kernel)) (Block.ok.part holds21_13 0 1478 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_11 2613 1405) (Block.part data21_12 0 1904))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2613 1405 (by decide +kernel)) (Block.ok.part holds21_12 0 1904 (by decide +kernel)))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_10 3688 331) (Block.part data21_11 0 2613))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3688 331 (by decide +kernel)) (Block.ok.part holds21_11 0 2613 (by decide +kernel)))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.part data21_10 737 2951)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 737 2951 (by decide +kernel))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_9 1528 2490) (Block.part data21_10 0 737))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 1528 2490 (by decide +kernel)) (Block.ok.part holds21_10 0 737 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 2624 1394) (Block.part data21_9 0 1528))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2624 1394 (by decide +kernel)) (Block.ok.part holds21_9 0 1528 (by decide +kernel)))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 3813 205) (Block.part data21_8 0 2624))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3813 205 (by decide +kernel)) (Block.ok.part holds21_8 0 2624 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.part data21_7 1336 2477)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_7 1336 2477 (by decide +kernel))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 2798 1220) (Block.part data21_7 0 1336))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2798 1220 (by decide +kernel)) (Block.ok.part holds21_7 0 1336 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.part data21_6 67 2731)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 67 2731 (by decide +kernel))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 809 3210) (Block.part data21_6 0 67))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 809 3210 (by decide +kernel)) (Block.ok.part holds21_6 0 67 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 1544 2474) (Block.part data21_5 0 809))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1544 2474 (by decide +kernel)) (Block.ok.part holds21_5 0 809 (by decide +kernel)))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2064 1954) (Block.part data21_4 0 1544))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2064 1954 (by decide +kernel)) (Block.ok.part holds21_4 0 1544 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2502 1516) (Block.part data21_3 0 2064))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2502 1516 (by decide +kernel)) (Block.ok.part holds21_3 0 2064 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2973 1045) (Block.part data21_2 0 2502))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2973 1045 (by decide +kernel)) (Block.ok.part holds21_2 0 2502 (by decide +kernel)))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3476 542) (Block.part data21_1 0 2973))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3476 542 (by decide +kernel)) (Block.ok.part holds21_1 0 2973 (by decide +kernel)))
