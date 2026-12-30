module

public import PeakReview.Proofs.Edge16S029.Part00041

/-! Terminal root 16. The kernel checks every transition on 167,044 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.part data21_39 63 3772)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_39 63 3772 (by decide +kernel))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_38 97 3882) (Block.part data21_39 0 63))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 97 3882 (by decide +kernel)) (Block.ok.part holds21_39 0 63 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_37 259 3719) (Block.part data21_38 0 97))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 259 3719 (by decide +kernel)) (Block.ok.part holds21_38 0 97 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_36 286 3693) (Block.part data21_37 0 259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 286 3693 (by decide +kernel)) (Block.ok.part holds21_37 0 259 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_35 198 3781) (Block.part data21_36 0 286))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 198 3781 (by decide +kernel)) (Block.ok.part holds21_36 0 286 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_34 164 3815) (Block.part data21_35 0 198))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 164 3815 (by decide +kernel)) (Block.ok.part holds21_35 0 198 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_33 115 3864) (Block.part data21_34 0 164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 115 3864 (by decide +kernel)) (Block.ok.part holds21_34 0 164 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_32 164 3815) (Block.part data21_33 0 115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 164 3815 (by decide +kernel)) (Block.ok.part holds21_33 0 115 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_31 264 3714) (Block.part data21_32 0 164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 264 3714 (by decide +kernel)) (Block.ok.part holds21_32 0 164 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_30 533 3446) (Block.part data21_31 0 264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 533 3446 (by decide +kernel)) (Block.ok.part holds21_31 0 264 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_29 704 3275) (Block.part data21_30 0 533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 704 3275 (by decide +kernel)) (Block.ok.part holds21_30 0 533 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_28 745 3234) (Block.part data21_29 0 704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 745 3234 (by decide +kernel)) (Block.ok.part holds21_29 0 704 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_27 869 3110) (Block.part data21_28 0 745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 869 3110 (by decide +kernel)) (Block.ok.part holds21_28 0 745 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_26 956 3023) (Block.part data21_27 0 869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 956 3023 (by decide +kernel)) (Block.ok.part holds21_27 0 869 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_25 985 2993) (Block.part data21_26 0 956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 985 2993 (by decide +kernel)) (Block.ok.part holds21_26 0 956 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_24 1239 2740) (Block.part data21_25 0 985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 1239 2740 (by decide +kernel)) (Block.ok.part holds21_25 0 985 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_23 1535 2444) (Block.part data21_24 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 1535 2444 (by decide +kernel)) (Block.ok.part holds21_24 0 1239 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_22 1952 2027) (Block.part data21_23 0 1535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 1952 2027 (by decide +kernel)) (Block.ok.part holds21_23 0 1535 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_21 2277 1702) (Block.part data21_22 0 1952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 2277 1702 (by decide +kernel)) (Block.ok.part holds21_22 0 1952 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_20 2493 1486) (Block.part data21_21 0 2277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2493 1486 (by decide +kernel)) (Block.ok.part holds21_21 0 2277 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_19 2652 1327) (Block.part data21_20 0 2493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2652 1327 (by decide +kernel)) (Block.ok.part holds21_20 0 2493 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_18 2993 985) (Block.part data21_19 0 2652))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 2993 985 (by decide +kernel)) (Block.ok.part holds21_19 0 2652 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_17 3417 562) (Block.part data21_18 0 2993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3417 562 (by decide +kernel)) (Block.ok.part holds21_18 0 2993 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_16 3892 87) (Block.part data21_17 0 3417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3892 87 (by decide +kernel)) (Block.ok.part holds21_17 0 3417 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.part data21_16 417 3475)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_16 417 3475 (by decide +kernel))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_15 970 3009) (Block.part data21_16 0 417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 970 3009 (by decide +kernel)) (Block.ok.part holds21_16 0 417 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_14 1398 2581) (Block.part data21_15 0 970))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1398 2581 (by decide +kernel)) (Block.ok.part holds21_15 0 970 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_13 1886 2093) (Block.part data21_14 0 1398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 1886 2093 (by decide +kernel)) (Block.ok.part holds21_14 0 1398 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_12 2269 1709) (Block.part data21_13 0 1886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2269 1709 (by decide +kernel)) (Block.ok.part holds21_13 0 1886 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_11 2770 1209) (Block.part data21_12 0 2269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2770 1209 (by decide +kernel)) (Block.ok.part holds21_12 0 2269 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_10 3176 803) (Block.part data21_11 0 2770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3176 803 (by decide +kernel)) (Block.ok.part holds21_11 0 2770 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_9 3577 402) (Block.part data21_10 0 3176))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3577 402 (by decide +kernel)) (Block.ok.part holds21_10 0 3176 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_8 3972 7) (Block.part data21_9 0 3577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3972 7 (by decide +kernel)) (Block.ok.part holds21_9 0 3577 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.part data21_8 428 3544)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_8 428 3544 (by decide +kernel))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 910 3069) (Block.part data21_8 0 428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 910 3069 (by decide +kernel)) (Block.ok.part holds21_8 0 428 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 1453 2525) (Block.part data21_7 0 910))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1453 2525 (by decide +kernel)) (Block.ok.part holds21_7 0 910 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 1886 2093) (Block.part data21_6 0 1453))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1886 2093 (by decide +kernel)) (Block.ok.part holds21_6 0 1453 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 2337 1642) (Block.part data21_5 0 1886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2337 1642 (by decide +kernel)) (Block.ok.part holds21_5 0 1886 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 2688 1291) (Block.part data21_4 0 2337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 2688 1291 (by decide +kernel)) (Block.ok.part holds21_4 0 2337 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 3120 859) (Block.part data21_3 0 2688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 3120 859 (by decide +kernel)) (Block.ok.part holds21_3 0 2688 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 3468 511) (Block.part data21_2 0 3120))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 3468 511 (by decide +kernel)) (Block.ok.part holds21_2 0 3120 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3790 188) (Block.part data21_1 0 3468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3790 188 (by decide +kernel)) (Block.ok.part holds21_1 0 3468 (by decide +kernel)))
