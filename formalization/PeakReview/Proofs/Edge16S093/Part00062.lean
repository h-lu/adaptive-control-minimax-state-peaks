module

public import PeakReview.Proofs.Edge16S093.Part00055

/-! Terminal root 16. The kernel checks every transition on 166,870 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 2354 1661) (Block.part data20_8 0 1893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2354 1661 (by decide +kernel)) (Block.ok.part holds20_8 0 1893 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 2945 1070) (Block.part data20_7 0 2354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2945 1070 (by decide +kernel)) (Block.ok.part holds20_7 0 2354 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 3484 531) (Block.part data20_6 0 2945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3484 531 (by decide +kernel)) (Block.ok.part holds20_6 0 2945 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 3960 55) (Block.part data20_5 0 3484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3960 55 (by decide +kernel)) (Block.ok.part holds20_5 0 3484 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.part data20_4 616 3344)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 616 3344 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 1249 2766) (Block.part data20_4 0 616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1249 2766 (by decide +kernel)) (Block.ok.part holds20_4 0 616 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 1939 2076) (Block.part data20_3 0 1249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1939 2076 (by decide +kernel)) (Block.ok.part holds20_3 0 1249 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2629 1386) (Block.part data20_2 0 1939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2629 1386 (by decide +kernel)) (Block.ok.part holds20_2 0 1939 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3339 676) (Block.part data20_1 0 2629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3339 676 (by decide +kernel)) (Block.ok.part holds20_1 0 2629 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3339)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3339 (by decide +kernel))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.part data19_39 130 3885)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_39 130 3885 (by decide +kernel))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_37 3987 28) (Block.add data19_38 (Block.part data19_39 0 130)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 3987 28 (by decide +kernel)) (Block.ok.add holds19_38 (Block.ok.part holds19_39 0 130 (by decide +kernel))))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_36 3782 232) (Block.part data19_37 0 3987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 3782 232 (by decide +kernel)) (Block.ok.part holds19_37 0 3987 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_35 3586 429) (Block.part data19_36 0 3782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 3586 429 (by decide +kernel)) (Block.ok.part holds19_36 0 3782 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_34 3318 696) (Block.part data19_35 0 3586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 3318 696 (by decide +kernel)) (Block.ok.part holds19_35 0 3586 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_33 3007 1008) (Block.part data19_34 0 3318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_33 3007 1008 (by decide +kernel)) (Block.ok.part holds19_34 0 3318 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_32 2595 1419) (Block.part data19_33 0 3007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 2595 1419 (by decide +kernel)) (Block.ok.part holds19_33 0 3007 (by decide +kernel)))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_31 2144 1871) (Block.part data19_32 0 2595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 2144 1871 (by decide +kernel)) (Block.ok.part holds19_32 0 2595 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_30 1862 2152) (Block.part data19_31 0 2144))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 1862 2152 (by decide +kernel)) (Block.ok.part holds19_31 0 2144 (by decide +kernel)))

theorem holds18_28 : Block.ok 16 data18_28 :=
  Block.pass (b := (Block.add (Block.part data19_29 1535 2480) (Block.part data19_30 0 1862))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 1535 2480 (by decide +kernel)) (Block.ok.part holds19_30 0 1862 (by decide +kernel)))

theorem holds18_27 : Block.ok 16 data18_27 :=
  Block.pass (b := (Block.add (Block.part data19_28 1062 2952) (Block.part data19_29 0 1535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 1062 2952 (by decide +kernel)) (Block.ok.part holds19_29 0 1535 (by decide +kernel)))

theorem holds18_26 : Block.ok 16 data18_26 :=
  Block.pass (b := (Block.add (Block.part data19_27 661 3354) (Block.part data19_28 0 1062))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_27 661 3354 (by decide +kernel)) (Block.ok.part holds19_28 0 1062 (by decide +kernel)))

theorem holds18_25 : Block.ok 16 data18_25 :=
  Block.pass (b := (Block.add (Block.part data19_26 409 3605) (Block.part data19_27 0 661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_26 409 3605 (by decide +kernel)) (Block.ok.part holds19_27 0 661 (by decide +kernel)))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_25 95 3920) (Block.part data19_26 0 409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 95 3920 (by decide +kernel)) (Block.ok.part holds19_26 0 409 (by decide +kernel)))

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_23 3822 193) (Block.add data19_24 (Block.part data19_25 0 95)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 3822 193 (by decide +kernel)) (Block.ok.add holds19_24 (Block.ok.part holds19_25 0 95 (by decide +kernel))))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_22 3538 476) (Block.part data19_23 0 3822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 3538 476 (by decide +kernel)) (Block.ok.part holds19_23 0 3822 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_21 3357 658) (Block.part data19_22 0 3538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 3357 658 (by decide +kernel)) (Block.ok.part holds19_22 0 3538 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_20 3077 937) (Block.part data19_21 0 3357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 3077 937 (by decide +kernel)) (Block.ok.part holds19_21 0 3357 (by decide +kernel)))

theorem holds18_19 : Block.ok 16 data18_19 :=
  Block.pass (b := (Block.add (Block.part data19_19 2809 1205) (Block.part data19_20 0 3077))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2809 1205 (by decide +kernel)) (Block.ok.part holds19_20 0 3077 (by decide +kernel)))

theorem holds18_18 : Block.ok 16 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_18 2588 1427) (Block.part data19_19 0 2809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 2588 1427 (by decide +kernel)) (Block.ok.part holds19_19 0 2809 (by decide +kernel)))

theorem holds18_17 : Block.ok 16 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_17 2418 1596) (Block.part data19_18 0 2588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 2418 1596 (by decide +kernel)) (Block.ok.part holds19_18 0 2588 (by decide +kernel)))

theorem holds18_16 : Block.ok 16 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_16 2110 1905) (Block.part data19_17 0 2418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 2110 1905 (by decide +kernel)) (Block.ok.part holds19_17 0 2418 (by decide +kernel)))

theorem holds18_15 : Block.ok 16 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_15 1754 2260) (Block.part data19_16 0 2110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 1754 2260 (by decide +kernel)) (Block.ok.part holds19_16 0 2110 (by decide +kernel)))

theorem holds18_14 : Block.ok 16 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_14 1471 2544) (Block.part data19_15 0 1754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 1471 2544 (by decide +kernel)) (Block.ok.part holds19_15 0 1754 (by decide +kernel)))

theorem holds18_13 : Block.ok 16 data18_13 :=
  Block.pass (b := (Block.add (Block.part data19_13 1217 2797) (Block.part data19_14 0 1471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 1217 2797 (by decide +kernel)) (Block.ok.part holds19_14 0 1471 (by decide +kernel)))

theorem holds18_12 : Block.ok 16 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_12 947 3068) (Block.part data19_13 0 1217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 947 3068 (by decide +kernel)) (Block.ok.part holds19_13 0 1217 (by decide +kernel)))

theorem holds18_11 : Block.ok 16 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_11 750 3264) (Block.part data19_12 0 947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 750 3264 (by decide +kernel)) (Block.ok.part holds19_12 0 947 (by decide +kernel)))

theorem holds18_10 : Block.ok 16 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_10 585 3430) (Block.part data19_11 0 750))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 585 3430 (by decide +kernel)) (Block.ok.part holds19_11 0 750 (by decide +kernel)))

theorem holds18_9 : Block.ok 16 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_9 512 3502) (Block.part data19_10 0 585))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 512 3502 (by decide +kernel)) (Block.ok.part holds19_10 0 585 (by decide +kernel)))

theorem holds18_8 : Block.ok 16 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_8 402 3613) (Block.part data19_9 0 512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 402 3613 (by decide +kernel)) (Block.ok.part holds19_9 0 512 (by decide +kernel)))

theorem holds18_7 : Block.ok 16 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_7 275 3739) (Block.part data19_8 0 402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 275 3739 (by decide +kernel)) (Block.ok.part holds19_8 0 402 (by decide +kernel)))

theorem holds18_6 : Block.ok 16 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_6 13 4002) (Block.part data19_7 0 275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 13 4002 (by decide +kernel)) (Block.ok.part holds19_7 0 275 (by decide +kernel)))
