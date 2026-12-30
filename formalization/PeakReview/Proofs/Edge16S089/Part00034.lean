module

public import PeakReview.Proofs.Edge16S089.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,139 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_30 2525 1466) (Block.part data21_31 0 2027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 2525 1466 (by decide +kernel)) (Block.ok.part holds21_31 0 2027 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_29 2984 1008) (Block.part data21_30 0 2525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 2984 1008 (by decide +kernel)) (Block.ok.part holds21_30 0 2525 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_28 3491 500) (Block.part data21_29 0 2984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 3491 500 (by decide +kernel)) (Block.ok.part holds21_29 0 2984 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.part data21_28 36 3455)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_28 36 3455 (by decide +kernel))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_27 545 3447) (Block.part data21_28 0 36))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 545 3447 (by decide +kernel)) (Block.ok.part holds21_28 0 36 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_26 929 3063) (Block.part data21_27 0 545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 929 3063 (by decide +kernel)) (Block.ok.part holds21_27 0 545 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_25 1455 2536) (Block.part data21_26 0 929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1455 2536 (by decide +kernel)) (Block.ok.part holds21_26 0 929 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_24 1995 1997) (Block.part data21_25 0 1455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 1995 1997 (by decide +kernel)) (Block.ok.part holds21_25 0 1455 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_23 2575 1416) (Block.part data21_24 0 1995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 2575 1416 (by decide +kernel)) (Block.ok.part holds21_24 0 1995 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_22 3198 794) (Block.part data21_23 0 2575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3198 794 (by decide +kernel)) (Block.ok.part holds21_23 0 2575 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_21 3634 358) (Block.part data21_22 0 3198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 3634 358 (by decide +kernel)) (Block.ok.part holds21_22 0 3198 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.part data21_21 203 3431)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_21 203 3431 (by decide +kernel))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_20 720 3271) (Block.part data21_21 0 203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 720 3271 (by decide +kernel)) (Block.ok.part holds21_21 0 203 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_19 1147 2845) (Block.part data21_20 0 720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 1147 2845 (by decide +kernel)) (Block.ok.part holds21_20 0 720 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_18 1511 2480) (Block.part data21_19 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 1511 2480 (by decide +kernel)) (Block.ok.part holds21_19 0 1147 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_17 1900 2092) (Block.part data21_18 0 1511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 1900 2092 (by decide +kernel)) (Block.ok.part holds21_18 0 1511 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_16 2350 1642) (Block.part data21_17 0 1900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 2350 1642 (by decide +kernel)) (Block.ok.part holds21_17 0 1900 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_15 2742 1249) (Block.part data21_16 0 2350))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 2742 1249 (by decide +kernel)) (Block.ok.part holds21_16 0 2350 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_14 3434 558) (Block.part data21_15 0 2742))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 3434 558 (by decide +kernel)) (Block.ok.part holds21_15 0 2742 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.part data21_14 216 3218)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_14 216 3218 (by decide +kernel))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_13 934 3058) (Block.part data21_14 0 216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 934 3058 (by decide +kernel)) (Block.ok.part holds21_14 0 216 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_12 1468 2523) (Block.part data21_13 0 934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1468 2523 (by decide +kernel)) (Block.ok.part holds21_13 0 934 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_11 1966 2026) (Block.part data21_12 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1966 2026 (by decide +kernel)) (Block.ok.part holds21_12 0 1468 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_10 2316 1675) (Block.part data21_11 0 1966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2316 1675 (by decide +kernel)) (Block.ok.part holds21_11 0 1966 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_9 2583 1409) (Block.part data21_10 0 2316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2583 1409 (by decide +kernel)) (Block.ok.part holds21_10 0 2316 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_8 2974 1018) (Block.part data21_9 0 2583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2974 1018 (by decide +kernel)) (Block.ok.part holds21_9 0 2583 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 3510 481) (Block.part data21_8 0 2974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3510 481 (by decide +kernel)) (Block.ok.part holds21_8 0 2974 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.part data21_7 21 3489)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_7 21 3489 (by decide +kernel))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 645 3347) (Block.part data21_7 0 21))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 645 3347 (by decide +kernel)) (Block.ok.part holds21_7 0 21 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 1277 2714) (Block.part data21_6 0 645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1277 2714 (by decide +kernel)) (Block.ok.part holds21_6 0 645 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 1907 2085) (Block.part data21_5 0 1277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1907 2085 (by decide +kernel)) (Block.ok.part holds21_5 0 1277 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2388 1604) (Block.part data21_4 0 1907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2388 1604 (by decide +kernel)) (Block.ok.part holds21_4 0 1907 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2932 1059) (Block.part data21_3 0 2388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2932 1059 (by decide +kernel)) (Block.ok.part holds21_3 0 2388 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3428 564) (Block.part data21_2 0 2932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3428 564 (by decide +kernel)) (Block.ok.part holds21_2 0 2932 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3762 229) (Block.part data21_1 0 3428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3762 229 (by decide +kernel)) (Block.ok.part holds21_1 0 3428 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3762)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3762 (by decide +kernel))

theorem holds19_83 : Block.ok 16 data19_83 :=
  Block.pass (b := (Block.part data20_79 588 3418)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_79 588 3418 (by decide +kernel))

theorem holds19_82 : Block.ok 16 data19_82 :=
  Block.pass (b := (Block.add (Block.part data20_78 1122 2883) (Block.part data20_79 0 588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_78 1122 2883 (by decide +kernel)) (Block.ok.part holds20_79 0 588 (by decide +kernel)))

theorem holds19_81 : Block.ok 16 data19_81 :=
  Block.pass (b := (Block.add (Block.part data20_77 1580 2425) (Block.part data20_78 0 1122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_77 1580 2425 (by decide +kernel)) (Block.ok.part holds20_78 0 1122 (by decide +kernel)))

theorem holds19_80 : Block.ok 16 data19_80 :=
  Block.pass (b := (Block.add (Block.part data20_76 1883 2122) (Block.part data20_77 0 1580))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_76 1883 2122 (by decide +kernel)) (Block.ok.part holds20_77 0 1580 (by decide +kernel)))

theorem holds19_79 : Block.ok 16 data19_79 :=
  Block.pass (b := (Block.add (Block.part data20_75 2187 1819) (Block.part data20_76 0 1883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_75 2187 1819 (by decide +kernel)) (Block.ok.part holds20_76 0 1883 (by decide +kernel)))

theorem holds19_78 : Block.ok 16 data19_78 :=
  Block.pass (b := (Block.add (Block.part data20_74 2506 1499) (Block.part data20_75 0 2187))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_74 2506 1499 (by decide +kernel)) (Block.ok.part holds20_75 0 2187 (by decide +kernel)))
