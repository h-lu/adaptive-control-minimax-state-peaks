module

public import PeakReview.Proofs.Edge16S040.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,077 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S040
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_9 2568 1379) (Block.part data21_10 0 2035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2568 1379 (by decide +kernel)) (Block.ok.part holds21_10 0 2035 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_8 3037 910) (Block.part data21_9 0 2568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3037 910 (by decide +kernel)) (Block.ok.part holds21_9 0 2568 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 3442 505) (Block.part data21_8 0 3037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3442 505 (by decide +kernel)) (Block.ok.part holds21_8 0 3037 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 3849 98) (Block.part data21_7 0 3442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3849 98 (by decide +kernel)) (Block.ok.part holds21_7 0 3442 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.part data21_6 362 3487)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_6 362 3487 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 965 2981) (Block.part data21_6 0 362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 965 2981 (by decide +kernel)) (Block.ok.part holds21_6 0 362 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 1479 2468) (Block.part data21_5 0 965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1479 2468 (by decide +kernel)) (Block.ok.part holds21_5 0 965 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 1970 1977) (Block.part data21_4 0 1479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1970 1977 (by decide +kernel)) (Block.ok.part holds21_4 0 1479 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2549 1398) (Block.part data21_3 0 1970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2549 1398 (by decide +kernel)) (Block.ok.part holds21_3 0 1970 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3107 840) (Block.part data21_2 0 2549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3107 840 (by decide +kernel)) (Block.ok.part holds21_2 0 2549 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3656 290) (Block.part data21_1 0 3107))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3656 290 (by decide +kernel)) (Block.ok.part holds21_1 0 3107 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3656)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3656 (by decide +kernel))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.part data20_40 819 3130)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_40 819 3130 (by decide +kernel))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_39 1502 2447) (Block.part data20_40 0 819))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 1502 2447 (by decide +kernel)) (Block.ok.part holds20_40 0 819 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_38 2039 1910) (Block.part data20_39 0 1502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 2039 1910 (by decide +kernel)) (Block.ok.part holds20_39 0 1502 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_37 2539 1410) (Block.part data20_38 0 2039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 2539 1410 (by decide +kernel)) (Block.ok.part holds20_38 0 2039 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_36 3045 904) (Block.part data20_37 0 2539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 3045 904 (by decide +kernel)) (Block.ok.part holds20_37 0 2539 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_35 3441 507) (Block.part data20_36 0 3045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 3441 507 (by decide +kernel)) (Block.ok.part holds20_36 0 3045 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_34 3758 191) (Block.part data20_35 0 3441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 3758 191 (by decide +kernel)) (Block.ok.part holds20_35 0 3441 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.part data20_34 180 3578)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_34 180 3578 (by decide +kernel))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_33 475 3474) (Block.part data20_34 0 180))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_33 475 3474 (by decide +kernel)) (Block.ok.part holds20_34 0 180 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_32 617 3332) (Block.part data20_33 0 475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 617 3332 (by decide +kernel)) (Block.ok.part holds20_33 0 475 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_31 555 3394) (Block.part data20_32 0 617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 555 3394 (by decide +kernel)) (Block.ok.part holds20_32 0 617 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_30 500 3448) (Block.part data20_31 0 555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 500 3448 (by decide +kernel)) (Block.ok.part holds20_31 0 555 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_29 633 3316) (Block.part data20_30 0 500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 633 3316 (by decide +kernel)) (Block.ok.part holds20_30 0 500 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_28 580 3369) (Block.part data20_29 0 633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 580 3369 (by decide +kernel)) (Block.ok.part holds20_29 0 633 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_27 441 3508) (Block.part data20_28 0 580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 441 3508 (by decide +kernel)) (Block.ok.part holds20_28 0 580 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_26 432 3517) (Block.part data20_27 0 441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 432 3517 (by decide +kernel)) (Block.ok.part holds20_27 0 441 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_25 301 3647) (Block.part data20_26 0 432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 301 3647 (by decide +kernel)) (Block.ok.part holds20_26 0 432 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_24 331 3618) (Block.part data20_25 0 301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 331 3618 (by decide +kernel)) (Block.ok.part holds20_25 0 301 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_23 385 3564) (Block.part data20_24 0 331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 385 3564 (by decide +kernel)) (Block.ok.part holds20_24 0 331 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_22 538 3411) (Block.part data20_23 0 385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 538 3411 (by decide +kernel)) (Block.ok.part holds20_23 0 385 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_21 673 3276) (Block.part data20_22 0 538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 673 3276 (by decide +kernel)) (Block.ok.part holds20_22 0 538 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_20 788 3160) (Block.part data20_21 0 673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 788 3160 (by decide +kernel)) (Block.ok.part holds20_21 0 673 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_19 869 3080) (Block.part data20_20 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 869 3080 (by decide +kernel)) (Block.ok.part holds20_20 0 788 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_18 1044 2905) (Block.part data20_19 0 869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 1044 2905 (by decide +kernel)) (Block.ok.part holds20_19 0 869 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_17 1364 2585) (Block.part data20_18 0 1044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 1364 2585 (by decide +kernel)) (Block.ok.part holds20_18 0 1044 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_16 1557 2392) (Block.part data20_17 0 1364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1557 2392 (by decide +kernel)) (Block.ok.part holds20_17 0 1364 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_15 1694 2254) (Block.part data20_16 0 1557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1694 2254 (by decide +kernel)) (Block.ok.part holds20_16 0 1557 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_14 2051 1898) (Block.part data20_15 0 1694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2051 1898 (by decide +kernel)) (Block.ok.part holds20_15 0 1694 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 2367 1582) (Block.part data20_14 0 2051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2367 1582 (by decide +kernel)) (Block.ok.part holds20_14 0 2051 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 2702 1247) (Block.part data20_13 0 2367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2702 1247 (by decide +kernel)) (Block.ok.part holds20_13 0 2367 (by decide +kernel)))
