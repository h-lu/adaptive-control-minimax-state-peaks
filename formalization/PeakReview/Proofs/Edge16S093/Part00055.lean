module

public import PeakReview.Proofs.Edge16S093.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,616 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S093
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 3702 233) (Block.part data21_9 0 3312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3702 233 (by decide +kernel)) (Block.ok.part holds21_9 0 3312 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.part data21_8 219 3483)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 219 3483 (by decide +kernel))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 896 3038) (Block.part data21_8 0 219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 896 3038 (by decide +kernel)) (Block.ok.part holds21_8 0 219 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 1624 2310) (Block.part data21_7 0 896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1624 2310 (by decide +kernel)) (Block.ok.part holds21_7 0 896 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 2425 1509) (Block.part data21_6 0 1624))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2425 1509 (by decide +kernel)) (Block.ok.part holds21_6 0 1624 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 3254 681) (Block.part data21_5 0 2425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3254 681 (by decide +kernel)) (Block.ok.part holds21_5 0 2425 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.part data21_4 35 3219)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_4 35 3219 (by decide +kernel))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 736 3198) (Block.part data21_4 0 35))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 736 3198 (by decide +kernel)) (Block.ok.part holds21_4 0 35 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1528 2406) (Block.part data21_3 0 736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1528 2406 (by decide +kernel)) (Block.ok.part holds21_3 0 736 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2259 1675) (Block.part data21_2 0 1528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2259 1675 (by decide +kernel)) (Block.ok.part holds21_2 0 1528 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3121 813) (Block.part data21_1 0 2259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3121 813 (by decide +kernel)) (Block.ok.part holds21_1 0 2259 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3121)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3121 (by decide +kernel))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.part data20_38 292 3724)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_38 292 3724 (by decide +kernel))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_37 361 3654) (Block.part data20_38 0 292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 361 3654 (by decide +kernel)) (Block.ok.part holds20_38 0 292 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_36 313 3702) (Block.part data20_37 0 361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 313 3702 (by decide +kernel)) (Block.ok.part holds20_37 0 361 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_35 136 3879) (Block.part data20_36 0 313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 136 3879 (by decide +kernel)) (Block.ok.part holds20_36 0 313 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_33 3876 139) (Block.add data20_34 (Block.part data20_35 0 136)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 3876 139 (by decide +kernel)) (Block.ok.add holds20_34 (Block.ok.part holds20_35 0 136 (by decide +kernel))))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_32 3646 369) (Block.part data20_33 0 3876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 3646 369 (by decide +kernel)) (Block.ok.part holds20_33 0 3876 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_31 3298 717) (Block.part data20_32 0 3646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 3298 717 (by decide +kernel)) (Block.ok.part holds20_32 0 3646 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_30 2935 1080) (Block.part data20_31 0 3298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 2935 1080 (by decide +kernel)) (Block.ok.part holds20_31 0 3298 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_29 2486 1530) (Block.part data20_30 0 2935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 2486 1530 (by decide +kernel)) (Block.ok.part holds20_30 0 2935 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_28 2029 1986) (Block.part data20_29 0 2486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 2029 1986 (by decide +kernel)) (Block.ok.part holds20_29 0 2486 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_27 1693 2322) (Block.part data20_28 0 2029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 1693 2322 (by decide +kernel)) (Block.ok.part holds20_28 0 2029 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_26 1374 2641) (Block.part data20_27 0 1693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 1374 2641 (by decide +kernel)) (Block.ok.part holds20_27 0 1693 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_25 1096 2919) (Block.part data20_26 0 1374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 1096 2919 (by decide +kernel)) (Block.ok.part holds20_26 0 1374 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_24 763 3252) (Block.part data20_25 0 1096))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 763 3252 (by decide +kernel)) (Block.ok.part holds20_25 0 1096 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_23 481 3534) (Block.part data20_24 0 763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 481 3534 (by decide +kernel)) (Block.ok.part holds20_24 0 763 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_22 259 3756) (Block.part data20_23 0 481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 259 3756 (by decide +kernel)) (Block.ok.part holds20_23 0 481 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_21 191 3824) (Block.part data20_22 0 259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 191 3824 (by decide +kernel)) (Block.ok.part holds20_22 0 259 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_20 98 3917) (Block.part data20_21 0 191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 98 3917 (by decide +kernel)) (Block.ok.part holds20_21 0 191 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_19 131 3885) (Block.part data20_20 0 98))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 131 3885 (by decide +kernel)) (Block.ok.part holds20_20 0 98 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_18 229 3786) (Block.part data20_19 0 131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 229 3786 (by decide +kernel)) (Block.ok.part holds20_19 0 131 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_17 344 3671) (Block.part data20_18 0 229))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 344 3671 (by decide +kernel)) (Block.ok.part holds20_18 0 229 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_16 410 3605) (Block.part data20_17 0 344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 410 3605 (by decide +kernel)) (Block.ok.part holds20_17 0 344 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_15 452 3563) (Block.part data20_16 0 410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 452 3563 (by decide +kernel)) (Block.ok.part holds20_16 0 410 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_14 432 3583) (Block.part data20_15 0 452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 432 3583 (by decide +kernel)) (Block.ok.part holds20_15 0 452 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 542 3473) (Block.part data20_14 0 432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 542 3473 (by decide +kernel)) (Block.ok.part holds20_14 0 432 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 683 3332) (Block.part data20_13 0 542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 683 3332 (by decide +kernel)) (Block.ok.part holds20_13 0 542 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 820 3195) (Block.part data20_12 0 683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 820 3195 (by decide +kernel)) (Block.ok.part holds20_12 0 683 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 1043 2972) (Block.part data20_11 0 820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 1043 2972 (by decide +kernel)) (Block.ok.part holds20_11 0 820 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 1475 2541) (Block.part data20_10 0 1043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 1475 2541 (by decide +kernel)) (Block.ok.part holds20_10 0 1043 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 1893 2122) (Block.part data20_9 0 1475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1893 2122 (by decide +kernel)) (Block.ok.part holds20_9 0 1475 (by decide +kernel)))
