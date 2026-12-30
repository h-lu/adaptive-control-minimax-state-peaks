module

public import PeakReview.Proofs.Edge20S017.Part00013

/-! Terminal root 20. The kernel checks every transition on 165,964 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S017
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_36 : Block.ok 20 data20_36 :=
  Block.pass (b := (Block.part data21_34 1129 2455)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_34 1129 2455 (by decide +kernel))

theorem holds20_35 : Block.ok 20 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_33 2160 1787) (Block.part data21_34 0 1129))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 2160 1787 (by decide +kernel)) (Block.ok.part holds21_34 0 1129 (by decide +kernel)))

theorem holds20_34 : Block.ok 20 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_32 2894 1052) (Block.part data21_33 0 2160))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2894 1052 (by decide +kernel)) (Block.ok.part holds21_33 0 2160 (by decide +kernel)))

theorem holds20_33 : Block.ok 20 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_31 3704 243) (Block.part data21_32 0 2894))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 3704 243 (by decide +kernel)) (Block.ok.part holds21_32 0 2894 (by decide +kernel)))

theorem holds20_32 : Block.ok 20 data20_32 :=
  Block.pass (b := (Block.part data21_31 453 3251)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_31 453 3251 (by decide +kernel))

theorem holds20_31 : Block.ok 20 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_30 1305 2642) (Block.part data21_31 0 453))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 1305 2642 (by decide +kernel)) (Block.ok.part holds21_31 0 453 (by decide +kernel)))

theorem holds20_30 : Block.ok 20 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_29 1980 1966) (Block.part data21_30 0 1305))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 1980 1966 (by decide +kernel)) (Block.ok.part holds21_30 0 1305 (by decide +kernel)))

theorem holds20_29 : Block.ok 20 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_28 2548 1399) (Block.part data21_29 0 1980))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 2548 1399 (by decide +kernel)) (Block.ok.part holds21_29 0 1980 (by decide +kernel)))

theorem holds20_28 : Block.ok 20 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_27 3071 876) (Block.part data21_28 0 2548))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 3071 876 (by decide +kernel)) (Block.ok.part holds21_28 0 2548 (by decide +kernel)))

theorem holds20_27 : Block.ok 20 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_26 3305 642) (Block.part data21_27 0 3071))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 3305 642 (by decide +kernel)) (Block.ok.part holds21_27 0 3071 (by decide +kernel)))

theorem holds20_26 : Block.ok 20 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_25 3454 492) (Block.part data21_26 0 3305))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 3454 492 (by decide +kernel)) (Block.ok.part holds21_26 0 3305 (by decide +kernel)))

theorem holds20_25 : Block.ok 20 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_24 3249 698) (Block.part data21_25 0 3454))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 3249 698 (by decide +kernel)) (Block.ok.part holds21_25 0 3454 (by decide +kernel)))

theorem holds20_24 : Block.ok 20 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_23 3065 882) (Block.part data21_24 0 3249))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 3065 882 (by decide +kernel)) (Block.ok.part holds21_24 0 3249 (by decide +kernel)))

theorem holds20_23 : Block.ok 20 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_22 2942 1005) (Block.part data21_23 0 3065))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 2942 1005 (by decide +kernel)) (Block.ok.part holds21_23 0 3065 (by decide +kernel)))

theorem holds20_22 : Block.ok 20 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_21 2863 1083) (Block.part data21_22 0 2942))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 2863 1083 (by decide +kernel)) (Block.ok.part holds21_22 0 2942 (by decide +kernel)))

theorem holds20_21 : Block.ok 20 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_20 2793 1154) (Block.part data21_21 0 2863))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2793 1154 (by decide +kernel)) (Block.ok.part holds21_21 0 2863 (by decide +kernel)))

theorem holds20_20 : Block.ok 20 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_19 2851 1096) (Block.part data21_20 0 2793))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2851 1096 (by decide +kernel)) (Block.ok.part holds21_20 0 2793 (by decide +kernel)))

theorem holds20_19 : Block.ok 20 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_18 2819 1127) (Block.part data21_19 0 2851))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 2819 1127 (by decide +kernel)) (Block.ok.part holds21_19 0 2851 (by decide +kernel)))

theorem holds20_18 : Block.ok 20 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_17 2428 1519) (Block.part data21_18 0 2819))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 2428 1519 (by decide +kernel)) (Block.ok.part holds21_18 0 2819 (by decide +kernel)))

theorem holds20_17 : Block.ok 20 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_16 2033 1914) (Block.part data21_17 0 2428))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 2033 1914 (by decide +kernel)) (Block.ok.part holds21_17 0 2428 (by decide +kernel)))

theorem holds20_16 : Block.ok 20 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_15 1677 2270) (Block.part data21_16 0 2033))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1677 2270 (by decide +kernel)) (Block.ok.part holds21_16 0 2033 (by decide +kernel)))

theorem holds20_15 : Block.ok 20 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_14 1485 2461) (Block.part data21_15 0 1677))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1485 2461 (by decide +kernel)) (Block.ok.part holds21_15 0 1677 (by decide +kernel)))

theorem holds20_14 : Block.ok 20 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_13 1280 2667) (Block.part data21_14 0 1485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 1280 2667 (by decide +kernel)) (Block.ok.part holds21_14 0 1485 (by decide +kernel)))

theorem holds20_13 : Block.ok 20 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_12 1109 2838) (Block.part data21_13 0 1280))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1109 2838 (by decide +kernel)) (Block.ok.part holds21_13 0 1280 (by decide +kernel)))

theorem holds20_12 : Block.ok 20 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_11 1123 2824) (Block.part data21_12 0 1109))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1123 2824 (by decide +kernel)) (Block.ok.part holds21_12 0 1109 (by decide +kernel)))

theorem holds20_11 : Block.ok 20 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 1195 2751) (Block.part data21_11 0 1123))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 1195 2751 (by decide +kernel)) (Block.ok.part holds21_11 0 1123 (by decide +kernel)))

theorem holds20_10 : Block.ok 20 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 1236 2711) (Block.part data21_10 0 1195))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 1236 2711 (by decide +kernel)) (Block.ok.part holds21_10 0 1195 (by decide +kernel)))

theorem holds20_9 : Block.ok 20 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 1533 2414) (Block.part data21_9 0 1236))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1533 2414 (by decide +kernel)) (Block.ok.part holds21_9 0 1236 (by decide +kernel)))

theorem holds20_8 : Block.ok 20 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 1798 2148) (Block.part data21_8 0 1533))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1798 2148 (by decide +kernel)) (Block.ok.part holds21_8 0 1533 (by decide +kernel)))

theorem holds20_7 : Block.ok 20 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 2108 1839) (Block.part data21_7 0 1798))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2108 1839 (by decide +kernel)) (Block.ok.part holds21_7 0 1798 (by decide +kernel)))

theorem holds20_6 : Block.ok 20 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 2516 1431) (Block.part data21_6 0 2108))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2516 1431 (by decide +kernel)) (Block.ok.part holds21_6 0 2108 (by decide +kernel)))

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 2766 1181) (Block.part data21_5 0 2516))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2766 1181 (by decide +kernel)) (Block.ok.part holds21_5 0 2516 (by decide +kernel)))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 3047 899) (Block.part data21_4 0 2766))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3047 899 (by decide +kernel)) (Block.ok.part holds21_4 0 2766 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 3277 670) (Block.part data21_3 0 3047))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3277 670 (by decide +kernel)) (Block.ok.part holds21_3 0 3047 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3334 613) (Block.part data21_2 0 3277))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3334 613 (by decide +kernel)) (Block.ok.part holds21_2 0 3277 (by decide +kernel)))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3635 311) (Block.part data21_1 0 3334))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3635 311 (by decide +kernel)) (Block.ok.part holds21_1 0 3334 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3635)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3635 (by decide +kernel))

theorem holds19_53 : Block.ok 20 data19_53 :=
  Block.pass (b := (Block.part data20_44 1981 1966)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_44 1981 1966 (by decide +kernel))

theorem holds19_52 : Block.ok 20 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_43 3770 176) (Block.part data20_44 0 1981))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 3770 176 (by decide +kernel)) (Block.ok.part holds20_44 0 1981 (by decide +kernel)))

theorem holds19_51 : Block.ok 20 data19_51 :=
  Block.pass (b := (Block.part data20_43 1232 2538)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_43 1232 2538 (by decide +kernel))

theorem holds19_50 : Block.ok 20 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_42 2476 1470) (Block.part data20_43 0 1232))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 2476 1470 (by decide +kernel)) (Block.ok.part holds20_43 0 1232 (by decide +kernel)))

theorem holds19_49 : Block.ok 20 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_41 3510 436) (Block.part data20_42 0 2476))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 3510 436 (by decide +kernel)) (Block.ok.part holds20_42 0 2476 (by decide +kernel)))
