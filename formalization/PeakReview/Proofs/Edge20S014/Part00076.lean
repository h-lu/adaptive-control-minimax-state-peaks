module

public import PeakReview.Proofs.Edge20S014.Part00069

/-! Terminal root 20. The kernel checks every transition on 167,946 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds11_18 : Block.ok 20 data11_18 :=
  Block.pass (b := (Block.add (Block.part data12_20 3939 1) (Block.add data12_21 (Block.part data12_22 0 658)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_20 3939 1 (by decide +kernel)) (Block.ok.add holds12_21 (Block.ok.part holds12_22 0 658 (by decide +kernel))))

theorem holds11_17 : Block.ok 20 data11_17 :=
  Block.pass (b := (Block.add (Block.part data12_19 3222 719) (Block.part data12_20 0 3939))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_19 3222 719 (by decide +kernel)) (Block.ok.part holds12_20 0 3939 (by decide +kernel)))

theorem holds11_16 : Block.ok 20 data11_16 :=
  Block.pass (b := (Block.add (Block.part data12_18 2517 1423) (Block.part data12_19 0 3222))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_18 2517 1423 (by decide +kernel)) (Block.ok.part holds12_19 0 3222 (by decide +kernel)))

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_17 1965 1976) (Block.part data12_18 0 2517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_17 1965 1976 (by decide +kernel)) (Block.ok.part holds12_18 0 2517 (by decide +kernel)))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_16 1423 2517) (Block.part data12_17 0 1965))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_16 1423 2517 (by decide +kernel)) (Block.ok.part holds12_17 0 1965 (by decide +kernel)))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_15 991 2950) (Block.part data12_16 0 1423))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 991 2950 (by decide +kernel)) (Block.ok.part holds12_16 0 1423 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_14 433 3508) (Block.part data12_15 0 991))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 433 3508 (by decide +kernel)) (Block.ok.part holds12_15 0 991 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_12 3827 114) (Block.add data12_13 (Block.part data12_14 0 433)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 3827 114 (by decide +kernel)) (Block.ok.add holds12_13 (Block.ok.part holds12_14 0 433 (by decide +kernel))))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_11 3161 779) (Block.part data12_12 0 3827))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 3161 779 (by decide +kernel)) (Block.ok.part holds12_12 0 3827 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_10 2436 1505) (Block.part data12_11 0 3161))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 2436 1505 (by decide +kernel)) (Block.ok.part holds12_11 0 3161 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_9 1718 2222) (Block.part data12_10 0 2436))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 1718 2222 (by decide +kernel)) (Block.ok.part holds12_10 0 2436 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_8 984 2957) (Block.part data12_9 0 1718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 984 2957 (by decide +kernel)) (Block.ok.part holds12_9 0 1718 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_7 321 3620) (Block.part data12_8 0 984))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 321 3620 (by decide +kernel)) (Block.ok.part holds12_8 0 984 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_5 3654 287) (Block.add data12_6 (Block.part data12_7 0 321)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 3654 287 (by decide +kernel)) (Block.ok.add holds12_6 (Block.ok.part holds12_7 0 321 (by decide +kernel))))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 3092 848) (Block.part data12_5 0 3654))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 3092 848 (by decide +kernel)) (Block.ok.part holds12_5 0 3654 (by decide +kernel)))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 2334 1607) (Block.part data12_4 0 3092))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2334 1607 (by decide +kernel)) (Block.ok.part holds12_4 0 3092 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 1569 2371) (Block.part data12_3 0 2334))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1569 2371 (by decide +kernel)) (Block.ok.part holds12_3 0 2334 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 773 3168) (Block.part data12_2 0 1569))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 773 3168 (by decide +kernel)) (Block.ok.part holds12_2 0 1569 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 773))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 773 (by decide +kernel)))

theorem holds10_23 : Block.ok 20 data10_23 :=
  Block.pass (b := (Block.add (Block.part data11_24 3530 458) data11_25)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_24 3530 458 (by decide +kernel)) holds11_25)

theorem holds10_22 : Block.ok 20 data10_22 :=
  Block.pass (b := (Block.add (Block.part data11_23 3041 947) (Block.part data11_24 0 3530))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_23 3041 947 (by decide +kernel)) (Block.ok.part holds11_24 0 3530 (by decide +kernel)))

theorem holds10_21 : Block.ok 20 data10_21 :=
  Block.pass (b := (Block.add (Block.part data11_22 2713 1275) (Block.part data11_23 0 3041))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_22 2713 1275 (by decide +kernel)) (Block.ok.part holds11_23 0 3041 (by decide +kernel)))

theorem holds10_20 : Block.ok 20 data10_20 :=
  Block.pass (b := (Block.add (Block.part data11_21 2545 1443) (Block.part data11_22 0 2713))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_21 2545 1443 (by decide +kernel)) (Block.ok.part holds11_22 0 2713 (by decide +kernel)))

theorem holds10_19 : Block.ok 20 data10_19 :=
  Block.pass (b := (Block.add (Block.part data11_20 2189 1800) (Block.part data11_21 0 2545))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_20 2189 1800 (by decide +kernel)) (Block.ok.part holds11_21 0 2545 (by decide +kernel)))

theorem holds10_18 : Block.ok 20 data10_18 :=
  Block.pass (b := (Block.add (Block.part data11_19 1778 2210) (Block.part data11_20 0 2189))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_19 1778 2210 (by decide +kernel)) (Block.ok.part holds11_20 0 2189 (by decide +kernel)))

theorem holds10_17 : Block.ok 20 data10_17 :=
  Block.pass (b := (Block.add (Block.part data11_18 1326 2662) (Block.part data11_19 0 1778))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_18 1326 2662 (by decide +kernel)) (Block.ok.part holds11_19 0 1778 (by decide +kernel)))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.add (Block.part data11_17 926 3062) (Block.part data11_18 0 1326))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_17 926 3062 (by decide +kernel)) (Block.ok.part holds11_18 0 1326 (by decide +kernel)))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_16 522 3466) (Block.part data11_17 0 926))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_16 522 3466 (by decide +kernel)) (Block.ok.part holds11_17 0 926 (by decide +kernel)))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_15 168 3821) (Block.part data11_16 0 522))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_15 168 3821 (by decide +kernel)) (Block.ok.part holds11_16 0 522 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_13 3857 131) (Block.add data11_14 (Block.part data11_15 0 168)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 3857 131 (by decide +kernel)) (Block.ok.add holds11_14 (Block.ok.part holds11_15 0 168 (by decide +kernel))))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_12 3509 479) (Block.part data11_13 0 3857))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 3509 479 (by decide +kernel)) (Block.ok.part holds11_13 0 3857 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_11 3284 704) (Block.part data11_12 0 3509))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 3284 704 (by decide +kernel)) (Block.ok.part holds11_12 0 3509 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_10 2996 993) (Block.part data11_11 0 3284))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 2996 993 (by decide +kernel)) (Block.ok.part holds11_11 0 3284 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_9 2578 1410) (Block.part data11_10 0 2996))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 2578 1410 (by decide +kernel)) (Block.ok.part holds11_10 0 2996 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_8 2260 1728) (Block.part data11_9 0 2578))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 2260 1728 (by decide +kernel)) (Block.ok.part holds11_9 0 2578 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_7 2066 1922) (Block.part data11_8 0 2260))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 2066 1922 (by decide +kernel)) (Block.ok.part holds11_8 0 2260 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_6 1848 2140) (Block.part data11_7 0 2066))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 1848 2140 (by decide +kernel)) (Block.ok.part holds11_7 0 2066 (by decide +kernel)))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_5 1656 2333) (Block.part data11_6 0 1848))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 1656 2333 (by decide +kernel)) (Block.ok.part holds11_6 0 1848 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 1374 2614) (Block.part data11_5 0 1656))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 1374 2614 (by decide +kernel)) (Block.ok.part holds11_5 0 1656 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 1127 2861) (Block.part data11_4 0 1374))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 1127 2861 (by decide +kernel)) (Block.ok.part holds11_4 0 1374 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 777 3211) (Block.part data11_3 0 1127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 777 3211 (by decide +kernel)) (Block.ok.part holds11_3 0 1127 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 370 3618) (Block.part data11_2 0 777))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 370 3618 (by decide +kernel)) (Block.ok.part holds11_2 0 777 (by decide +kernel)))
