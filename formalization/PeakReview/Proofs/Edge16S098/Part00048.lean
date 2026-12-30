module

public import PeakReview.Proofs.Edge16S098.Part00041

/-! Terminal root 16. The kernel checks every transition on 168,898 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S098
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_38 1856 2146) (Block.part data21_39 0 2456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 1856 2146 (by decide +kernel)) (Block.ok.part holds21_39 0 2456 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_37 1327 2674) (Block.part data21_38 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 1327 2674 (by decide +kernel)) (Block.ok.part holds21_38 0 1856 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_36 849 3152) (Block.part data21_37 0 1327))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 849 3152 (by decide +kernel)) (Block.ok.part holds21_37 0 1327 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_35 303 3698) (Block.part data21_36 0 849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 303 3698 (by decide +kernel)) (Block.ok.part holds21_36 0 849 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_33 3795 206) (Block.add data21_34 (Block.part data21_35 0 303)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 3795 206 (by decide +kernel)) (Block.ok.add holds21_34 (Block.ok.part holds21_35 0 303 (by decide +kernel))))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_32 3312 689) (Block.part data21_33 0 3795))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 3312 689 (by decide +kernel)) (Block.ok.part holds21_33 0 3795 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_31 2828 1173) (Block.part data21_32 0 3312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 2828 1173 (by decide +kernel)) (Block.ok.part holds21_32 0 3312 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_30 2362 1640) (Block.part data21_31 0 2828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 2362 1640 (by decide +kernel)) (Block.ok.part holds21_31 0 2828 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_29 1965 2036) (Block.part data21_30 0 2362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 1965 2036 (by decide +kernel)) (Block.ok.part holds21_30 0 2362 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_28 1568 2433) (Block.part data21_29 0 1965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 1568 2433 (by decide +kernel)) (Block.ok.part holds21_29 0 1965 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_27 1335 2666) (Block.part data21_28 0 1568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 1335 2666 (by decide +kernel)) (Block.ok.part holds21_28 0 1568 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_26 1166 2835) (Block.part data21_27 0 1335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 1166 2835 (by decide +kernel)) (Block.ok.part holds21_27 0 1335 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_25 1041 2961) (Block.part data21_26 0 1166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1041 2961 (by decide +kernel)) (Block.ok.part holds21_26 0 1166 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_24 839 3162) (Block.part data21_25 0 1041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 839 3162 (by decide +kernel)) (Block.ok.part holds21_25 0 1041 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_23 596 3405) (Block.part data21_24 0 839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 596 3405 (by decide +kernel)) (Block.ok.part holds21_24 0 839 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_22 358 3643) (Block.part data21_23 0 596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 358 3643 (by decide +kernel)) (Block.ok.part holds21_23 0 596 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_21 226 3776) (Block.part data21_22 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 226 3776 (by decide +kernel)) (Block.ok.part holds21_22 0 358 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_20 60 3941) (Block.part data21_21 0 226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 60 3941 (by decide +kernel)) (Block.ok.part holds21_21 0 226 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_18 3987 14) (Block.add data21_19 (Block.part data21_20 0 60)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 3987 14 (by decide +kernel)) (Block.ok.add holds21_19 (Block.ok.part holds21_20 0 60 (by decide +kernel))))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.part data21_18 120 3867)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_18 120 3867 (by decide +kernel))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_17 106 3896) (Block.part data21_18 0 120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 106 3896 (by decide +kernel)) (Block.ok.part holds21_18 0 120 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_16 159 3842) (Block.part data21_17 0 106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 159 3842 (by decide +kernel)) (Block.ok.part holds21_17 0 106 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_15 300 3701) (Block.part data21_16 0 159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 300 3701 (by decide +kernel)) (Block.ok.part holds21_16 0 159 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_14 316 3685) (Block.part data21_15 0 300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 316 3685 (by decide +kernel)) (Block.ok.part holds21_15 0 300 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_13 428 3573) (Block.part data21_14 0 316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 428 3573 (by decide +kernel)) (Block.ok.part holds21_14 0 316 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_12 474 3528) (Block.part data21_13 0 428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 474 3528 (by decide +kernel)) (Block.ok.part holds21_13 0 428 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_11 575 3426) (Block.part data21_12 0 474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 575 3426 (by decide +kernel)) (Block.ok.part holds21_12 0 474 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_10 622 3379) (Block.part data21_11 0 575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 622 3379 (by decide +kernel)) (Block.ok.part holds21_11 0 575 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_9 834 3167) (Block.part data21_10 0 622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 834 3167 (by decide +kernel)) (Block.ok.part holds21_10 0 622 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 1092 2910) (Block.part data21_9 0 834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 1092 2910 (by decide +kernel)) (Block.ok.part holds21_9 0 834 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 1475 2526) (Block.part data21_8 0 1092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1475 2526 (by decide +kernel)) (Block.ok.part holds21_8 0 1092 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 1803 2198) (Block.part data21_7 0 1475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1803 2198 (by decide +kernel)) (Block.ok.part holds21_7 0 1475 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 2025 1976) (Block.part data21_6 0 1803))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2025 1976 (by decide +kernel)) (Block.ok.part holds21_6 0 1803 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 2340 1662) (Block.part data21_5 0 2025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2340 1662 (by decide +kernel)) (Block.ok.part holds21_5 0 2025 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2662 1339) (Block.part data21_4 0 2340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2662 1339 (by decide +kernel)) (Block.ok.part holds21_4 0 2340 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2933 1068) (Block.part data21_3 0 2662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2933 1068 (by decide +kernel)) (Block.ok.part holds21_3 0 2662 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3223 778) (Block.part data21_2 0 2933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3223 778 (by decide +kernel)) (Block.ok.part holds21_2 0 2933 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3490 511) (Block.part data21_1 0 3223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3490 511 (by decide +kernel)) (Block.ok.part holds21_1 0 3223 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3490)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3490 (by decide +kernel))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_40 3309 718) data20_41)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 3309 718 (by decide +kernel)) holds20_41)

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_39 2425 1602) (Block.part data20_40 0 3309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 2425 1602 (by decide +kernel)) (Block.ok.part holds20_40 0 3309 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_38 1703 2324) (Block.part data20_39 0 2425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 1703 2324 (by decide +kernel)) (Block.ok.part holds20_39 0 2425 (by decide +kernel)))
