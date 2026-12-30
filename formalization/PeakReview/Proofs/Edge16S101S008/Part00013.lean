module

public import PeakReview.Proofs.Edge16S101S008.Part00006

/-! Terminal root 16. The kernel checks every transition on 167,264 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_4 1666 2351) (Block.part data12_5 0 179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 1666 2351 (by decide +kernel)) (Block.ok.part holds12_5 0 179 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_3 3195 823) (Block.part data12_4 0 1666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 3195 823 (by decide +kernel)) (Block.ok.part holds12_4 0 1666 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.part data12_3 603 2592)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_3 603 2592 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_2 2032 1986) (Block.part data12_3 0 603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 2032 1986 (by decide +kernel)) (Block.ok.part holds12_3 0 603 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_1 3344 674) (Block.part data12_2 0 2032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 3344 674 (by decide +kernel)) (Block.ok.part holds12_2 0 2032 (by decide +kernel)))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.part data12_1 970 2374)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 970 2374 (by decide +kernel))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 2591 1426) (Block.part data12_1 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 2591 1426 (by decide +kernel)) (Block.ok.part holds12_1 0 970 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 2591)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 2591 (by decide +kernel))

theorem holds10_25 : Block.ok 16 data10_25 :=
  Block.pass (b := (Block.part data11_17 984 3020)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_17 984 3020 (by decide +kernel))

theorem holds10_24 : Block.ok 16 data10_24 :=
  Block.pass (b := (Block.add (Block.part data11_16 1896 2108) (Block.part data11_17 0 984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_16 1896 2108 (by decide +kernel)) (Block.ok.part holds11_17 0 984 (by decide +kernel)))

theorem holds10_23 : Block.ok 16 data10_23 :=
  Block.pass (b := (Block.add (Block.part data11_15 2822 1181) (Block.part data11_16 0 1896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_15 2822 1181 (by decide +kernel)) (Block.ok.part holds11_16 0 1896 (by decide +kernel)))

theorem holds10_22 : Block.ok 16 data10_22 :=
  Block.pass (b := (Block.add (Block.part data11_14 3776 228) (Block.part data11_15 0 2822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 3776 228 (by decide +kernel)) (Block.ok.part holds11_15 0 2822 (by decide +kernel)))

theorem holds10_21 : Block.ok 16 data10_21 :=
  Block.pass (b := (Block.part data11_14 628 3148)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_14 628 3148 (by decide +kernel))

theorem holds10_20 : Block.ok 16 data10_20 :=
  Block.pass (b := (Block.add (Block.part data11_13 1461 2543) (Block.part data11_14 0 628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 1461 2543 (by decide +kernel)) (Block.ok.part holds11_14 0 628 (by decide +kernel)))

theorem holds10_19 : Block.ok 16 data10_19 :=
  Block.pass (b := (Block.add (Block.part data11_12 2605 1398) (Block.part data11_13 0 1461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 2605 1398 (by decide +kernel)) (Block.ok.part holds11_13 0 1461 (by decide +kernel)))

theorem holds10_18 : Block.ok 16 data10_18 :=
  Block.pass (b := (Block.add (Block.part data11_11 3825 179) (Block.part data11_12 0 2605))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 3825 179 (by decide +kernel)) (Block.ok.part holds11_12 0 2605 (by decide +kernel)))

theorem holds10_17 : Block.ok 16 data10_17 :=
  Block.pass (b := (Block.part data11_11 1026 2799)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_11 1026 2799 (by decide +kernel))

theorem holds10_16 : Block.ok 16 data10_16 :=
  Block.pass (b := (Block.add (Block.part data11_10 2360 1643) (Block.part data11_11 0 1026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 2360 1643 (by decide +kernel)) (Block.ok.part holds11_11 0 1026 (by decide +kernel)))

theorem holds10_15 : Block.ok 16 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_9 3717 287) (Block.part data11_10 0 2360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 3717 287 (by decide +kernel)) (Block.ok.part holds11_10 0 2360 (by decide +kernel)))

theorem holds10_14 : Block.ok 16 data10_14 :=
  Block.pass (b := (Block.part data11_9 990 2727)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_9 990 2727 (by decide +kernel))

theorem holds10_13 : Block.ok 16 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_8 2498 1506) (Block.part data11_9 0 990))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 2498 1506 (by decide +kernel)) (Block.ok.part holds11_9 0 990 (by decide +kernel)))

theorem holds10_12 : Block.ok 16 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_7 3928 75) (Block.part data11_8 0 2498))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3928 75 (by decide +kernel)) (Block.ok.part holds11_8 0 2498 (by decide +kernel)))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.part data11_7 1302 2626)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_7 1302 2626 (by decide +kernel))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_6 2606 1398) (Block.part data11_7 0 1302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 2606 1398 (by decide +kernel)) (Block.ok.part holds11_7 0 1302 (by decide +kernel)))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_5 3946 57) (Block.part data11_6 0 2606))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 3946 57 (by decide +kernel)) (Block.ok.part holds11_6 0 2606 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.part data11_5 1331 2615)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_5 1331 2615 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_4 2711 1293) (Block.part data11_5 0 1331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 2711 1293 (by decide +kernel)) (Block.ok.part holds11_5 0 1331 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_3 3944 60) (Block.part data11_4 0 2711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 3944 60 (by decide +kernel)) (Block.ok.part holds11_4 0 2711 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_3 1185 2759)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 1185 2759 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_2 2503 1500) (Block.part data11_3 0 1185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2503 1500 (by decide +kernel)) (Block.ok.part holds11_3 0 1185 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 3758 246) (Block.part data11_2 0 2503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 3758 246 (by decide +kernel)) (Block.ok.part holds11_2 0 2503 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 1144 2614)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 1144 2614 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2638 1365) (Block.part data11_1 0 1144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2638 1365 (by decide +kernel)) (Block.ok.part holds11_1 0 1144 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2638)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2638 (by decide +kernel))

theorem holds9_33 : Block.ok 16 data9_33 :=
  Block.pass (b := (Block.part data10_25 914 3065)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_25 914 3065 (by decide +kernel))

theorem holds9_32 : Block.ok 16 data9_32 :=
  Block.pass (b := (Block.add (Block.part data10_24 1595 2383) (Block.part data10_25 0 914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_24 1595 2383 (by decide +kernel)) (Block.ok.part holds10_25 0 914 (by decide +kernel)))

theorem holds9_31 : Block.ok 16 data9_31 :=
  Block.pass (b := (Block.add (Block.part data10_23 2207 1772) (Block.part data10_24 0 1595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_23 2207 1772 (by decide +kernel)) (Block.ok.part holds10_24 0 1595 (by decide +kernel)))

theorem holds9_30 : Block.ok 16 data9_30 :=
  Block.pass (b := (Block.add (Block.part data10_22 2922 1056) (Block.part data10_23 0 2207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_22 2922 1056 (by decide +kernel)) (Block.ok.part holds10_23 0 2207 (by decide +kernel)))

theorem holds9_29 : Block.ok 16 data9_29 :=
  Block.pass (b := (Block.add (Block.part data10_21 3577 402) (Block.part data10_22 0 2922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_21 3577 402 (by decide +kernel)) (Block.ok.part holds10_22 0 2922 (by decide +kernel)))

theorem holds9_28 : Block.ok 16 data9_28 :=
  Block.pass (b := (Block.part data10_21 221 3356)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_21 221 3356 (by decide +kernel))

theorem holds9_27 : Block.ok 16 data9_27 :=
  Block.pass (b := (Block.add (Block.part data10_20 849 3129) (Block.part data10_21 0 221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_20 849 3129 (by decide +kernel)) (Block.ok.part holds10_21 0 221 (by decide +kernel)))

theorem holds9_26 : Block.ok 16 data9_26 :=
  Block.pass (b := (Block.add (Block.part data10_19 1639 2340) (Block.part data10_20 0 849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_19 1639 2340 (by decide +kernel)) (Block.ok.part holds10_20 0 849 (by decide +kernel)))
