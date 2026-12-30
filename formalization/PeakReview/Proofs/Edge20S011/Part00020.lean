module

public import PeakReview.Proofs.Edge20S011.Part00013

/-! Terminal root 20. The kernel checks every transition on 166,449 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_5 : Block.ok 20 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 934 2894) (Block.part data21_4 0 1))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 934 2894 (by decide +kernel)) (Block.ok.part holds21_4 0 1 (by decide +kernel)))

theorem holds20_4 : Block.ok 20 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_2 2132 1696) (Block.part data21_3 0 934))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2132 1696 (by decide +kernel)) (Block.ok.part holds21_3 0 934 (by decide +kernel)))

theorem holds20_3 : Block.ok 20 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_1 3278 550) (Block.part data21_2 0 2132))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3278 550 (by decide +kernel)) (Block.ok.part holds21_2 0 2132 (by decide +kernel)))

theorem holds20_2 : Block.ok 20 data20_2 :=
  Block.pass (b := (Block.part data21_1 700 2578)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_1 700 2578 (by decide +kernel))

theorem holds20_1 : Block.ok 20 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2204 1624) (Block.part data21_1 0 700))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2204 1624 (by decide +kernel)) (Block.ok.part holds21_1 0 700 (by decide +kernel)))

theorem holds20_0 : Block.ok 20 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2204)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2204 (by decide +kernel))

theorem holds19_31 : Block.ok 20 data19_31 :=
  Block.pass (b := (Block.part data20_23 1449 2500)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_23 1449 2500 (by decide +kernel))

theorem holds19_30 : Block.ok 20 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_22 2940 1009) (Block.part data20_23 0 1449))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 2940 1009 (by decide +kernel)) (Block.ok.part holds20_23 0 1449 (by decide +kernel)))

theorem holds19_29 : Block.ok 20 data19_29 :=
  Block.pass (b := (Block.part data20_22 580 2360)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_22 580 2360 (by decide +kernel))

theorem holds19_28 : Block.ok 20 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_21 1978 1971) (Block.part data20_22 0 580))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 1978 1971 (by decide +kernel)) (Block.ok.part holds20_22 0 580 (by decide +kernel)))

theorem holds19_27 : Block.ok 20 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_20 3103 846) (Block.part data20_21 0 1978))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 3103 846 (by decide +kernel)) (Block.ok.part holds20_21 0 1978 (by decide +kernel)))

theorem holds19_26 : Block.ok 20 data19_26 :=
  Block.pass (b := (Block.part data20_20 139 2964)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_20 139 2964 (by decide +kernel))

theorem holds19_25 : Block.ok 20 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_19 1206 2743) (Block.part data20_20 0 139))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 1206 2743 (by decide +kernel)) (Block.ok.part holds20_20 0 139 (by decide +kernel)))

theorem holds19_24 : Block.ok 20 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_18 2235 1714) (Block.part data20_19 0 1206))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 2235 1714 (by decide +kernel)) (Block.ok.part holds20_19 0 1206 (by decide +kernel)))

theorem holds19_23 : Block.ok 20 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_17 3235 714) (Block.part data20_18 0 2235))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3235 714 (by decide +kernel)) (Block.ok.part holds20_18 0 2235 (by decide +kernel)))

theorem holds19_22 : Block.ok 20 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_16 3928 21) (Block.part data20_17 0 3235))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3928 21 (by decide +kernel)) (Block.ok.part holds20_17 0 3235 (by decide +kernel)))

theorem holds19_21 : Block.ok 20 data19_21 :=
  Block.pass (b := (Block.part data20_16 437 3491)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_16 437 3491 (by decide +kernel))

theorem holds19_20 : Block.ok 20 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_15 1144 2805) (Block.part data20_16 0 437))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1144 2805 (by decide +kernel)) (Block.ok.part holds20_16 0 437 (by decide +kernel)))

theorem holds19_19 : Block.ok 20 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_14 2006 1943) (Block.part data20_15 0 1144))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2006 1943 (by decide +kernel)) (Block.ok.part holds20_15 0 1144 (by decide +kernel)))

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_13 2799 1150) (Block.part data20_14 0 2006))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2799 1150 (by decide +kernel)) (Block.ok.part holds20_14 0 2006 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_12 3426 522) (Block.part data20_13 0 2799))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3426 522 (by decide +kernel)) (Block.ok.part holds20_13 0 2799 (by decide +kernel)))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_11 3874 75) (Block.part data20_12 0 3426))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3874 75 (by decide +kernel)) (Block.ok.part holds20_12 0 3426 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.part data20_11 326 3548)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_11 326 3548 (by decide +kernel))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_10 877 3072) (Block.part data20_11 0 326))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 877 3072 (by decide +kernel)) (Block.ok.part holds20_11 0 326 (by decide +kernel)))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_9 1578 2371) (Block.part data20_10 0 877))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1578 2371 (by decide +kernel)) (Block.ok.part holds20_10 0 877 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_8 2393 1556) (Block.part data20_9 0 1578))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2393 1556 (by decide +kernel)) (Block.ok.part holds20_9 0 1578 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_7 2975 974) (Block.part data20_8 0 2393))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2975 974 (by decide +kernel)) (Block.ok.part holds20_8 0 2393 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_6 3702 247) (Block.part data20_7 0 2975))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3702 247 (by decide +kernel)) (Block.ok.part holds20_7 0 2975 (by decide +kernel)))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.part data20_6 591 3111)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_6 591 3111 (by decide +kernel))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_5 1688 2261) (Block.part data20_6 0 591))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1688 2261 (by decide +kernel)) (Block.ok.part holds20_6 0 591 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_4 2715 1234) (Block.part data20_5 0 1688))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 2715 1234 (by decide +kernel)) (Block.ok.part holds20_5 0 1688 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_3 3546 403) (Block.part data20_4 0 2715))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3546 403 (by decide +kernel)) (Block.ok.part holds20_4 0 2715 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.part data20_3 590 2956)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_3 590 2956 (by decide +kernel))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_2 1674 2275) (Block.part data20_3 0 590))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1674 2275 (by decide +kernel)) (Block.ok.part holds20_3 0 590 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_1 3056 893) (Block.part data20_2 0 1674))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3056 893 (by decide +kernel)) (Block.ok.part holds20_2 0 1674 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.part data20_1 733 2323)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_1 733 2323 (by decide +kernel))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2246 1702) (Block.part data20_1 0 733))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2246 1702 (by decide +kernel)) (Block.ok.part holds20_1 0 733 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2246)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2246 (by decide +kernel))

theorem holds18_38 : Block.ok 20 data18_38 :=
  Block.pass (b := (Block.part data19_31 571 3398)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_31 571 3398 (by decide +kernel))

theorem holds18_37 : Block.ok 20 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_30 1471 2497) (Block.part data19_31 0 571))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 1471 2497 (by decide +kernel)) (Block.ok.part holds19_31 0 571 (by decide +kernel)))

theorem holds18_36 : Block.ok 20 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_29 2563 1405) (Block.part data19_30 0 1471))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_29 2563 1405 (by decide +kernel)) (Block.ok.part holds19_30 0 1471 (by decide +kernel)))

theorem holds18_35 : Block.ok 20 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_28 3621 348) (Block.part data19_29 0 2563))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_28 3621 348 (by decide +kernel)) (Block.ok.part holds19_29 0 2563 (by decide +kernel)))
