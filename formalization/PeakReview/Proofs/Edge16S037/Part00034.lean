module

public import PeakReview.Proofs.Edge16S037.Part00027

/-! Terminal root 16. The kernel checks every transition on 168,730 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S037
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_24 3361 626) (Block.part data21_25 0 3112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 3361 626 (by decide +kernel)) (Block.ok.part holds21_25 0 3112 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_23 3642 346) (Block.part data21_24 0 3361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 3642 346 (by decide +kernel)) (Block.ok.part holds21_24 0 3361 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_22 3927 60) (Block.part data21_23 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3927 60 (by decide +kernel)) (Block.ok.part holds21_23 0 3642 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.part data21_22 356 3571)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_22 356 3571 (by decide +kernel))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_21 764 3224) (Block.part data21_22 0 356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 764 3224 (by decide +kernel)) (Block.ok.part holds21_22 0 356 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_20 1091 2897) (Block.part data21_21 0 764))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 1091 2897 (by decide +kernel)) (Block.ok.part holds21_21 0 764 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_19 1517 2470) (Block.part data21_20 0 1091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 1517 2470 (by decide +kernel)) (Block.ok.part holds21_20 0 1091 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_18 1945 2043) (Block.part data21_19 0 1517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 1945 2043 (by decide +kernel)) (Block.ok.part holds21_19 0 1517 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_17 2167 1820) (Block.part data21_18 0 1945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 2167 1820 (by decide +kernel)) (Block.ok.part holds21_18 0 1945 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_16 2444 1544) (Block.part data21_17 0 2167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 2444 1544 (by decide +kernel)) (Block.ok.part holds21_17 0 2167 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_15 2692 1295) (Block.part data21_16 0 2444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 2692 1295 (by decide +kernel)) (Block.ok.part holds21_16 0 2444 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_14 2937 1051) (Block.part data21_15 0 2692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2937 1051 (by decide +kernel)) (Block.ok.part holds21_15 0 2692 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_13 3169 818) (Block.part data21_14 0 2937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 3169 818 (by decide +kernel)) (Block.ok.part holds21_14 0 2937 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_12 3436 552) (Block.part data21_13 0 3169))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3436 552 (by decide +kernel)) (Block.ok.part holds21_13 0 3169 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_11 3587 400) (Block.part data21_12 0 3436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3587 400 (by decide +kernel)) (Block.ok.part holds21_12 0 3436 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_10 3830 158) (Block.part data21_11 0 3587))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3830 158 (by decide +kernel)) (Block.ok.part holds21_11 0 3587 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.part data21_10 50 3780)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_10 50 3780 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 360 3628) (Block.part data21_10 0 50))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 360 3628 (by decide +kernel)) (Block.ok.part holds21_10 0 50 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 663 3324) (Block.part data21_9 0 360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 663 3324 (by decide +kernel)) (Block.ok.part holds21_9 0 360 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 981 3007) (Block.part data21_8 0 663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 981 3007 (by decide +kernel)) (Block.ok.part holds21_8 0 663 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 1417 2570) (Block.part data21_7 0 981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1417 2570 (by decide +kernel)) (Block.ok.part holds21_7 0 981 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 1837 2151) (Block.part data21_6 0 1417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1837 2151 (by decide +kernel)) (Block.ok.part holds21_6 0 1417 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 2228 1759) (Block.part data21_5 0 1837))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2228 1759 (by decide +kernel)) (Block.ok.part holds21_5 0 1837 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2439 1549) (Block.part data21_4 0 2228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2439 1549 (by decide +kernel)) (Block.ok.part holds21_4 0 2228 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2740 1247) (Block.part data21_3 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2740 1247 (by decide +kernel)) (Block.ok.part holds21_3 0 2439 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3058 930) (Block.part data21_2 0 2740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3058 930 (by decide +kernel)) (Block.ok.part holds21_2 0 2740 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3518 469) (Block.part data21_1 0 3058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3518 469 (by decide +kernel)) (Block.ok.part holds21_1 0 3058 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3518)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3518 (by decide +kernel))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.part data20_33 616 3406)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_33 616 3406 (by decide +kernel))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_32 1136 2885) (Block.part data20_33 0 616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 1136 2885 (by decide +kernel)) (Block.ok.part holds20_33 0 616 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_31 1660 2362) (Block.part data20_32 0 1136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 1660 2362 (by decide +kernel)) (Block.ok.part holds20_32 0 1136 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_30 2228 1793) (Block.part data20_31 0 1660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 2228 1793 (by decide +kernel)) (Block.ok.part holds20_31 0 1660 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_29 2479 1543) (Block.part data20_30 0 2228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 2479 1543 (by decide +kernel)) (Block.ok.part holds20_30 0 2228 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_28 2641 1380) (Block.part data20_29 0 2479))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 2641 1380 (by decide +kernel)) (Block.ok.part holds20_29 0 2479 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_27 2929 1093) (Block.part data20_28 0 2641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 2929 1093 (by decide +kernel)) (Block.ok.part holds20_28 0 2641 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_26 3151 870) (Block.part data20_27 0 2929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 3151 870 (by decide +kernel)) (Block.ok.part holds20_27 0 2929 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_25 3243 779) (Block.part data20_26 0 3151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 3243 779 (by decide +kernel)) (Block.ok.part holds20_26 0 3151 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_24 3385 636) (Block.part data20_25 0 3243))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 3385 636 (by decide +kernel)) (Block.ok.part holds20_25 0 3243 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_23 3732 290) (Block.part data20_24 0 3385))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3732 290 (by decide +kernel)) (Block.ok.part holds20_24 0 3385 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_22 3934 87) (Block.part data20_23 0 3732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3934 87 (by decide +kernel)) (Block.ok.part holds20_23 0 3732 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_21 3962 60) (Block.part data20_22 0 3934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 3962 60 (by decide +kernel)) (Block.ok.part holds20_22 0 3934 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_20 4005 16) (Block.part data20_21 0 3962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 4005 16 (by decide +kernel)) (Block.ok.part holds20_21 0 3962 (by decide +kernel)))
