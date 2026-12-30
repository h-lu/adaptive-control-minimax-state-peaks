module

public import PeakReview.Proofs.Edge16S092.Part00055

/-! Terminal root 16. The kernel checks every transition on 167,993 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_29 177 3823) (Block.part data20_30 0 690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 177 3823 (by decide +kernel)) (Block.ok.part holds20_30 0 690 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_27 3975 25) (Block.add data20_28 (Block.part data20_29 0 177)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 3975 25 (by decide +kernel)) (Block.ok.add holds20_28 (Block.ok.part holds20_29 0 177 (by decide +kernel))))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_26 3637 362) (Block.part data20_27 0 3975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 3637 362 (by decide +kernel)) (Block.ok.part holds20_27 0 3975 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_25 3371 629) (Block.part data20_26 0 3637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 3371 629 (by decide +kernel)) (Block.ok.part holds20_26 0 3637 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_24 2972 1027) (Block.part data20_25 0 3371))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_24 2972 1027 (by decide +kernel)) (Block.ok.part holds20_25 0 3371 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_23 2691 1309) (Block.part data20_24 0 2972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 2691 1309 (by decide +kernel)) (Block.ok.part holds20_24 0 2972 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_22 2295 1704) (Block.part data20_23 0 2691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 2295 1704 (by decide +kernel)) (Block.ok.part holds20_23 0 2691 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_21 1897 2103) (Block.part data20_22 0 2295))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 1897 2103 (by decide +kernel)) (Block.ok.part holds20_22 0 2295 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_20 1333 2666) (Block.part data20_21 0 1897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 1333 2666 (by decide +kernel)) (Block.ok.part holds20_21 0 1897 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_19 1012 2988) (Block.part data20_20 0 1333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 1012 2988 (by decide +kernel)) (Block.ok.part holds20_20 0 1333 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_18 687 3312) (Block.part data20_19 0 1012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 687 3312 (by decide +kernel)) (Block.ok.part holds20_19 0 1012 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_17 458 3542) (Block.part data20_18 0 687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 458 3542 (by decide +kernel)) (Block.ok.part holds20_18 0 687 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_16 84 3915) (Block.part data20_17 0 458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 84 3915 (by decide +kernel)) (Block.ok.part holds20_17 0 458 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_14 3825 174) (Block.add data20_15 (Block.part data20_16 0 84)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3825 174 (by decide +kernel)) (Block.ok.add holds20_15 (Block.ok.part holds20_16 0 84 (by decide +kernel))))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 3631 369) (Block.part data20_14 0 3825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 3631 369 (by decide +kernel)) (Block.ok.part holds20_14 0 3825 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 3478 521) (Block.part data20_13 0 3631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 3478 521 (by decide +kernel)) (Block.ok.part holds20_13 0 3631 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 3442 558) (Block.part data20_12 0 3478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 3442 558 (by decide +kernel)) (Block.ok.part holds20_12 0 3478 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 3412 587) (Block.part data20_11 0 3442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3412 587 (by decide +kernel)) (Block.ok.part holds20_11 0 3442 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 3524 476) (Block.part data20_10 0 3412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3524 476 (by decide +kernel)) (Block.ok.part holds20_10 0 3412 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 3642 357) (Block.part data20_9 0 3524))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3642 357 (by decide +kernel)) (Block.ok.part holds20_9 0 3524 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 3708 292) (Block.part data20_8 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 3708 292 (by decide +kernel)) (Block.ok.part holds20_8 0 3642 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 3942 57) (Block.part data20_7 0 3708))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3942 57 (by decide +kernel)) (Block.ok.part holds20_7 0 3708 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.part data20_6 151 3791)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_6 151 3791 (by decide +kernel))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 554 3446) (Block.part data20_6 0 151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 554 3446 (by decide +kernel)) (Block.ok.part holds20_6 0 151 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 1069 2930) (Block.part data20_5 0 554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1069 2930 (by decide +kernel)) (Block.ok.part holds20_5 0 554 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 1510 2490) (Block.part data20_4 0 1069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1510 2490 (by decide +kernel)) (Block.ok.part holds20_4 0 1069 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 1924 2075) (Block.part data20_3 0 1510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1924 2075 (by decide +kernel)) (Block.ok.part holds20_3 0 1510 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2440 1560) (Block.part data20_2 0 1924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2440 1560 (by decide +kernel)) (Block.ok.part holds20_2 0 1924 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3055 944) (Block.part data20_1 0 2440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3055 944 (by decide +kernel)) (Block.ok.part holds20_1 0 2440 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3055)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3055 (by decide +kernel))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_52 3041 968) data19_53)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 3041 968 (by decide +kernel)) holds19_53)

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_51 2106 1902) (Block.part data19_52 0 3041))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 2106 1902 (by decide +kernel)) (Block.ok.part holds19_52 0 3041 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_50 1153 2856) (Block.part data19_51 0 2106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 1153 2856 (by decide +kernel)) (Block.ok.part holds19_51 0 2106 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_49 218 3790) (Block.part data19_50 0 1153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 218 3790 (by decide +kernel)) (Block.ok.part holds19_50 0 1153 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_47 3247 762) (Block.add data19_48 (Block.part data19_49 0 218)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 3247 762 (by decide +kernel)) (Block.ok.add holds19_48 (Block.ok.part holds19_49 0 218 (by decide +kernel))))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_46 2205 1803) (Block.part data19_47 0 3247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 2205 1803 (by decide +kernel)) (Block.ok.part holds19_47 0 3247 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_45 1194 2815) (Block.part data19_46 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 1194 2815 (by decide +kernel)) (Block.ok.part holds19_46 0 2205 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_44 250 3758) (Block.part data19_45 0 1194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 250 3758 (by decide +kernel)) (Block.ok.part holds19_45 0 1194 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_42 3323 685) (Block.add data19_43 (Block.part data19_44 0 250)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 3323 685 (by decide +kernel)) (Block.ok.add holds19_43 (Block.ok.part holds19_44 0 250 (by decide +kernel))))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_41 2313 1696) (Block.part data19_42 0 3323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 2313 1696 (by decide +kernel)) (Block.ok.part holds19_42 0 3323 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_40 1464 2545) (Block.part data19_41 0 2313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 1464 2545 (by decide +kernel)) (Block.ok.part holds19_41 0 2313 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_39 484 3524) (Block.part data19_40 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 484 3524 (by decide +kernel)) (Block.ok.part holds19_40 0 1464 (by decide +kernel)))
