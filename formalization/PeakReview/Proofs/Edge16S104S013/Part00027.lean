module

public import PeakReview.Proofs.Edge16S104S013.Part00020

/-! Terminal root 16. The kernel checks every transition on 164,179 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_5 1307 2708) (Block.part data7_6 0 1573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 1307 2708 (by decide +kernel)) (Block.ok.part holds7_6 0 1573 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 1011 3005) (Block.part data7_5 0 1307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1011 3005 (by decide +kernel)) (Block.ok.part holds7_5 0 1307 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 755 3261) (Block.part data7_4 0 1011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 755 3261 (by decide +kernel)) (Block.ok.part holds7_4 0 1011 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 482 3533) (Block.part data7_3 0 755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 482 3533 (by decide +kernel)) (Block.ok.part holds7_3 0 755 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 219 3797) (Block.part data7_2 0 482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 219 3797 (by decide +kernel)) (Block.ok.part holds7_2 0 482 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 219 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_27 3259 744) data6_28)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 3259 744 (by decide +kernel)) holds6_28)

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_26 2457 1546) (Block.part data6_27 0 3259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_26 2457 1546 (by decide +kernel)) (Block.ok.part holds6_27 0 3259 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_25 1398 2605) (Block.part data6_26 0 2457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 1398 2605 (by decide +kernel)) (Block.ok.part holds6_26 0 2457 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_24 422 3581) (Block.part data6_25 0 1398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 422 3581 (by decide +kernel)) (Block.ok.part holds6_25 0 1398 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_22 3447 556) (Block.add data6_23 (Block.part data6_24 0 422)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3447 556 (by decide +kernel)) (Block.ok.add holds6_23 (Block.ok.part holds6_24 0 422 (by decide +kernel))))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_21 2422 1580) (Block.part data6_22 0 3447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 2422 1580 (by decide +kernel)) (Block.ok.part holds6_22 0 3447 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_20 1395 2608) (Block.part data6_21 0 2422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 1395 2608 (by decide +kernel)) (Block.ok.part holds6_21 0 2422 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_19 366 3637) (Block.part data6_20 0 1395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 366 3637 (by decide +kernel)) (Block.ok.part holds6_20 0 1395 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 3375 628) (Block.add data6_18 (Block.part data6_19 0 366)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 3375 628 (by decide +kernel)) (Block.ok.add holds6_18 (Block.ok.part holds6_19 0 366 (by decide +kernel))))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 2275 1728) (Block.part data6_17 0 3375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 2275 1728 (by decide +kernel)) (Block.ok.part holds6_17 0 3375 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_15 1368 2635) (Block.part data6_16 0 2275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 1368 2635 (by decide +kernel)) (Block.ok.part holds6_16 0 2275 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_14 565 3437) (Block.part data6_15 0 1368))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 565 3437 (by decide +kernel)) (Block.ok.part holds6_15 0 1368 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 3802 201) (Block.add data6_13 (Block.part data6_14 0 565)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 3802 201 (by decide +kernel)) (Block.ok.add holds6_13 (Block.ok.part holds6_14 0 565 (by decide +kernel))))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 2980 1023) (Block.part data6_12 0 3802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 2980 1023 (by decide +kernel)) (Block.ok.part holds6_12 0 3802 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 2171 1832) (Block.part data6_11 0 2980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2171 1832 (by decide +kernel)) (Block.ok.part holds6_11 0 2980 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 1245 2758) (Block.part data6_10 0 2171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 1245 2758 (by decide +kernel)) (Block.ok.part holds6_10 0 2171 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 660 3343) (Block.part data6_9 0 1245))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 660 3343 (by decide +kernel)) (Block.ok.part holds6_9 0 1245 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 3955 48) (Block.add data6_7 (Block.part data6_8 0 660)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 3955 48 (by decide +kernel)) (Block.ok.add holds6_7 (Block.ok.part holds6_8 0 660 (by decide +kernel))))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 3269 734) (Block.part data6_6 0 3955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3269 734 (by decide +kernel)) (Block.ok.part holds6_6 0 3955 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 2689 1314) (Block.part data6_5 0 3269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2689 1314 (by decide +kernel)) (Block.ok.part holds6_5 0 3269 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 2021 1982) (Block.part data6_4 0 2689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2021 1982 (by decide +kernel)) (Block.ok.part holds6_4 0 2689 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1342 2661) (Block.part data6_3 0 2021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1342 2661 (by decide +kernel)) (Block.ok.part holds6_3 0 2021 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 676 3327) (Block.part data6_2 0 1342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 676 3327 (by decide +kernel)) (Block.ok.part holds6_2 0 1342 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 676 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_22 3331 582) data5_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 3331 582 (by decide +kernel)) holds5_23)

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_21 2584 1329) (Block.part data5_22 0 3331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 2584 1329 (by decide +kernel)) (Block.ok.part holds5_22 0 3331 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_20 1759 2154) (Block.part data5_21 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 1759 2154 (by decide +kernel)) (Block.ok.part holds5_21 0 2584 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_19 724 3189) (Block.part data5_20 0 1759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 724 3189 (by decide +kernel)) (Block.ok.part holds5_20 0 1759 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_17 3753 160) (Block.add data5_18 (Block.part data5_19 0 724)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 3753 160 (by decide +kernel)) (Block.ok.add holds5_18 (Block.ok.part holds5_19 0 724 (by decide +kernel))))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_16 2973 940) (Block.part data5_17 0 3753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 2973 940 (by decide +kernel)) (Block.ok.part holds5_17 0 3753 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 2375 1538) (Block.part data5_16 0 2973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 2375 1538 (by decide +kernel)) (Block.ok.part holds5_16 0 2973 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 1892 2021) (Block.part data5_15 0 2375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1892 2021 (by decide +kernel)) (Block.ok.part holds5_15 0 2375 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 965 2948) (Block.part data5_14 0 1892))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 965 2948 (by decide +kernel)) (Block.ok.part holds5_14 0 1892 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 118 3795) (Block.part data5_13 0 965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 118 3795 (by decide +kernel)) (Block.ok.part holds5_13 0 965 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 3189 724) (Block.add data5_11 (Block.part data5_12 0 118)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3189 724 (by decide +kernel)) (Block.ok.add holds5_11 (Block.ok.part holds5_12 0 118 (by decide +kernel))))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 2428 1485) (Block.part data5_10 0 3189))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 2428 1485 (by decide +kernel)) (Block.ok.part holds5_10 0 3189 (by decide +kernel)))
