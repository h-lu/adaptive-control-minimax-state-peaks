module

public import PeakReview.Proofs.Edge20S007.Part00027

/-! Terminal root 20. The kernel checks every transition on 165,547 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_18 : Block.ok 20 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_16 3071 771) (Block.part data20_17 0 2284))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3071 771 (by decide +kernel)) (Block.ok.part holds20_17 0 2284 (by decide +kernel)))

theorem holds19_17 : Block.ok 20 data19_17 :=
  Block.pass (b := (Block.part data20_16 114 2957)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_16 114 2957 (by decide +kernel))

theorem holds19_16 : Block.ok 20 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_15 771 3071) (Block.part data20_16 0 114))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 771 3071 (by decide +kernel)) (Block.ok.part holds20_16 0 114 (by decide +kernel)))

theorem holds19_15 : Block.ok 20 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_14 1376 2465) (Block.part data20_15 0 771))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1376 2465 (by decide +kernel)) (Block.ok.part holds20_15 0 771 (by decide +kernel)))

theorem holds19_14 : Block.ok 20 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_13 2002 1840) (Block.part data20_14 0 1376))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2002 1840 (by decide +kernel)) (Block.ok.part holds20_14 0 1376 (by decide +kernel)))

theorem holds19_13 : Block.ok 20 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_12 2483 1359) (Block.part data20_13 0 2002))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2483 1359 (by decide +kernel)) (Block.ok.part holds20_13 0 2002 (by decide +kernel)))

theorem holds19_12 : Block.ok 20 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_11 3092 750) (Block.part data20_12 0 2483))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3092 750 (by decide +kernel)) (Block.ok.part holds20_12 0 2483 (by decide +kernel)))

theorem holds19_11 : Block.ok 20 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_10 3737 105) (Block.part data20_11 0 3092))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3737 105 (by decide +kernel)) (Block.ok.part holds20_11 0 3092 (by decide +kernel)))

theorem holds19_10 : Block.ok 20 data19_10 :=
  Block.pass (b := (Block.part data20_10 507 3230)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_10 507 3230 (by decide +kernel))

theorem holds19_9 : Block.ok 20 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 964 2878) (Block.part data20_10 0 507))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 964 2878 (by decide +kernel)) (Block.ok.part holds20_10 0 507 (by decide +kernel)))

theorem holds19_8 : Block.ok 20 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 1316 2526) (Block.part data20_9 0 964))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1316 2526 (by decide +kernel)) (Block.ok.part holds20_9 0 964 (by decide +kernel)))

theorem holds19_7 : Block.ok 20 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 1428 2413) (Block.part data20_8 0 1316))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1428 2413 (by decide +kernel)) (Block.ok.part holds20_8 0 1316 (by decide +kernel)))

theorem holds19_6 : Block.ok 20 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 1448 2394) (Block.part data20_7 0 1428))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1448 2394 (by decide +kernel)) (Block.ok.part holds20_7 0 1428 (by decide +kernel)))

theorem holds19_5 : Block.ok 20 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1323 2519) (Block.part data20_6 0 1448))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1323 2519 (by decide +kernel)) (Block.ok.part holds20_6 0 1448 (by decide +kernel)))

theorem holds19_4 : Block.ok 20 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 1110 2732) (Block.part data20_5 0 1323))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1110 2732 (by decide +kernel)) (Block.ok.part holds20_5 0 1323 (by decide +kernel)))

theorem holds19_3 : Block.ok 20 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 787 3055) (Block.part data20_4 0 1110))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 787 3055 (by decide +kernel)) (Block.ok.part holds20_4 0 1110 (by decide +kernel)))

theorem holds19_2 : Block.ok 20 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 445 3397) (Block.part data20_3 0 787))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 445 3397 (by decide +kernel)) (Block.ok.part holds20_3 0 787 (by decide +kernel)))

theorem holds19_1 : Block.ok 20 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 179 3663) (Block.part data20_2 0 445))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 179 3663 (by decide +kernel)) (Block.ok.part holds20_2 0 445 (by decide +kernel)))

theorem holds19_0 : Block.ok 20 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 179))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 179 (by decide +kernel)))

theorem holds18_25 : Block.ok 20 data18_25 :=
  Block.pass (b := (Block.part data19_22 757 3253)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_22 757 3253 (by decide +kernel))

theorem holds18_24 : Block.ok 20 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_21 1585 2424) (Block.part data19_22 0 757))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 1585 2424 (by decide +kernel)) (Block.ok.part holds19_22 0 757 (by decide +kernel)))

theorem holds18_23 : Block.ok 20 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_20 2228 1782) (Block.part data19_21 0 1585))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_20 2228 1782 (by decide +kernel)) (Block.ok.part holds19_21 0 1585 (by decide +kernel)))

theorem holds18_22 : Block.ok 20 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_19 2753 1256) (Block.part data19_20 0 2228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_19 2753 1256 (by decide +kernel)) (Block.ok.part holds19_20 0 2228 (by decide +kernel)))

theorem holds18_21 : Block.ok 20 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_18 3240 769) (Block.part data19_19 0 2753))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_18 3240 769 (by decide +kernel)) (Block.ok.part holds19_19 0 2753 (by decide +kernel)))

theorem holds18_20 : Block.ok 20 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_17 3822 188) (Block.part data19_18 0 3240))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_17 3822 188 (by decide +kernel)) (Block.ok.part holds19_18 0 3240 (by decide +kernel)))

theorem holds18_19 : Block.ok 20 data18_19 :=
  Block.pass (b := (Block.part data19_17 439 3383)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_17 439 3383 (by decide +kernel))

theorem holds18_18 : Block.ok 20 data18_18 :=
  Block.pass (b := (Block.add (Block.part data19_16 1188 2821) (Block.part data19_17 0 439))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_16 1188 2821 (by decide +kernel)) (Block.ok.part holds19_17 0 439 (by decide +kernel)))

theorem holds18_17 : Block.ok 20 data18_17 :=
  Block.pass (b := (Block.add (Block.part data19_15 1871 2138) (Block.part data19_16 0 1188))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_15 1871 2138 (by decide +kernel)) (Block.ok.part holds19_16 0 1188 (by decide +kernel)))

theorem holds18_16 : Block.ok 20 data18_16 :=
  Block.pass (b := (Block.add (Block.part data19_14 2522 1488) (Block.part data19_15 0 1871))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_14 2522 1488 (by decide +kernel)) (Block.ok.part holds19_15 0 1871 (by decide +kernel)))

theorem holds18_15 : Block.ok 20 data18_15 :=
  Block.pass (b := (Block.add (Block.part data19_13 3225 784) (Block.part data19_14 0 2522))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_13 3225 784 (by decide +kernel)) (Block.ok.part holds19_14 0 2522 (by decide +kernel)))

theorem holds18_14 : Block.ok 20 data18_14 :=
  Block.pass (b := (Block.add (Block.part data19_12 3887 122) (Block.part data19_13 0 3225))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_12 3887 122 (by decide +kernel)) (Block.ok.part holds19_13 0 3225 (by decide +kernel)))

theorem holds18_13 : Block.ok 20 data18_13 :=
  Block.pass (b := (Block.part data19_12 595 3292)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds19_12 595 3292 (by decide +kernel))

theorem holds18_12 : Block.ok 20 data18_12 :=
  Block.pass (b := (Block.add (Block.part data19_11 1232 2778) (Block.part data19_12 0 595))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_11 1232 2778 (by decide +kernel)) (Block.ok.part holds19_12 0 595 (by decide +kernel)))

theorem holds18_11 : Block.ok 20 data18_11 :=
  Block.pass (b := (Block.add (Block.part data19_10 1902 2107) (Block.part data19_11 0 1232))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_10 1902 2107 (by decide +kernel)) (Block.ok.part holds19_11 0 1232 (by decide +kernel)))

theorem holds18_10 : Block.ok 20 data18_10 :=
  Block.pass (b := (Block.add (Block.part data19_9 2409 1600) (Block.part data19_10 0 1902))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_9 2409 1600 (by decide +kernel)) (Block.ok.part holds19_10 0 1902 (by decide +kernel)))

theorem holds18_9 : Block.ok 20 data18_9 :=
  Block.pass (b := (Block.add (Block.part data19_8 2926 1084) (Block.part data19_9 0 2409))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_8 2926 1084 (by decide +kernel)) (Block.ok.part holds19_9 0 2409 (by decide +kernel)))

theorem holds18_8 : Block.ok 20 data18_8 :=
  Block.pass (b := (Block.add (Block.part data19_7 3224 785) (Block.part data19_8 0 2926))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_7 3224 785 (by decide +kernel)) (Block.ok.part holds19_8 0 2926 (by decide +kernel)))

theorem holds18_7 : Block.ok 20 data18_7 :=
  Block.pass (b := (Block.add (Block.part data19_6 3399 610) (Block.part data19_7 0 3224))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_6 3399 610 (by decide +kernel)) (Block.ok.part holds19_7 0 3224 (by decide +kernel)))

theorem holds18_6 : Block.ok 20 data18_6 :=
  Block.pass (b := (Block.add (Block.part data19_5 3501 509) (Block.part data19_6 0 3399))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_5 3501 509 (by decide +kernel)) (Block.ok.part holds19_6 0 3399 (by decide +kernel)))

theorem holds18_5 : Block.ok 20 data18_5 :=
  Block.pass (b := (Block.add (Block.part data19_4 3487 522) (Block.part data19_5 0 3501))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_4 3487 522 (by decide +kernel)) (Block.ok.part holds19_5 0 3501 (by decide +kernel)))

theorem holds18_4 : Block.ok 20 data18_4 :=
  Block.pass (b := (Block.add (Block.part data19_3 3569 440) (Block.part data19_4 0 3487))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_3 3569 440 (by decide +kernel)) (Block.ok.part holds19_4 0 3487 (by decide +kernel)))

theorem holds18_3 : Block.ok 20 data18_3 :=
  Block.pass (b := (Block.add (Block.part data19_2 3610 400) (Block.part data19_3 0 3569))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_2 3610 400 (by decide +kernel)) (Block.ok.part holds19_3 0 3569 (by decide +kernel)))
