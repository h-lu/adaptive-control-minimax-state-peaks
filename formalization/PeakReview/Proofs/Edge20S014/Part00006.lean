module

public import PeakReview.Proofs.Edge20S014S000.Part00009
public import PeakReview.Proofs.Edge20S014S001.Part00016
public import PeakReview.Proofs.Edge20S014S002.Part00010
public import PeakReview.Proofs.Edge20S014S003.Part00014
public import PeakReview.Proofs.Edge20S014S004.Part00018
public import PeakReview.Proofs.Edge20S014S005.Part00019
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge20S014.Data

/-! Terminal root 20. The kernel checks every transition on 167,713 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S014
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 20 := .inr (by decide)

theorem holds18_79 : Block.ok 20 data18_79 :=
  Block.pass (b := (Block.part Edge20S014S005.data0_11 715 3285)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S014S005.holds0_11 715 3285 (by decide +kernel))

theorem holds18_78 : Block.ok 20 data18_78 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S005.data0_10 1523 2477) (Block.part Edge20S014S005.data0_11 0 715))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S005.holds0_10 1523 2477 (by decide +kernel)) (Block.ok.part Edge20S014S005.holds0_11 0 715 (by decide +kernel)))

theorem holds18_77 : Block.ok 20 data18_77 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S005.data0_9 2345 1655) (Block.part Edge20S014S005.data0_10 0 1523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S005.holds0_9 2345 1655 (by decide +kernel)) (Block.ok.part Edge20S014S005.holds0_10 0 1523 (by decide +kernel)))

theorem holds18_76 : Block.ok 20 data18_76 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S005.data0_8 2895 1105) (Block.part Edge20S014S005.data0_9 0 2345))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S005.holds0_8 2895 1105 (by decide +kernel)) (Block.ok.part Edge20S014S005.holds0_9 0 2345 (by decide +kernel)))

theorem holds18_75 : Block.ok 20 data18_75 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S005.data0_7 3305 695) (Block.part Edge20S014S005.data0_8 0 2895))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S005.holds0_7 3305 695 (by decide +kernel)) (Block.ok.part Edge20S014S005.holds0_8 0 2895 (by decide +kernel)))

theorem holds18_74 : Block.ok 20 data18_74 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S005.data0_6 3659 341) (Block.part Edge20S014S005.data0_7 0 3305))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S005.holds0_6 3659 341 (by decide +kernel)) (Block.ok.part Edge20S014S005.holds0_7 0 3305 (by decide +kernel)))

theorem holds18_73 : Block.ok 20 data18_73 :=
  Block.pass (b := (Block.part Edge20S014S005.data0_6 38 3621)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S014S005.holds0_6 38 3621 (by decide +kernel))

theorem holds18_72 : Block.ok 20 data18_72 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S005.data0_5 427 3573) (Block.part Edge20S014S005.data0_6 0 38))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S005.holds0_5 427 3573 (by decide +kernel)) (Block.ok.part Edge20S014S005.holds0_6 0 38 (by decide +kernel)))

theorem holds18_71 : Block.ok 20 data18_71 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S005.data0_4 633 3367) (Block.part Edge20S014S005.data0_5 0 427))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S005.holds0_4 633 3367 (by decide +kernel)) (Block.ok.part Edge20S014S005.holds0_5 0 427 (by decide +kernel)))

theorem holds18_70 : Block.ok 20 data18_70 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S005.data0_3 1002 2998) (Block.part Edge20S014S005.data0_4 0 633))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S005.holds0_3 1002 2998 (by decide +kernel)) (Block.ok.part Edge20S014S005.holds0_4 0 633 (by decide +kernel)))

theorem holds18_69 : Block.ok 20 data18_69 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S005.data0_2 1431 2569) (Block.part Edge20S014S005.data0_3 0 1002))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S005.holds0_2 1431 2569 (by decide +kernel)) (Block.ok.part Edge20S014S005.holds0_3 0 1002 (by decide +kernel)))

theorem holds18_68 : Block.ok 20 data18_68 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S005.data0_1 1946 2054) (Block.part Edge20S014S005.data0_2 0 1431))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S005.holds0_1 1946 2054 (by decide +kernel)) (Block.ok.part Edge20S014S005.holds0_2 0 1431 (by decide +kernel)))

theorem holds18_67 : Block.ok 20 data18_67 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S005.data0_0 2559 1440) (Block.part Edge20S014S005.data0_1 0 1946))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S005.holds0_0 2559 1440 (by decide +kernel)) (Block.ok.part Edge20S014S005.holds0_1 0 1946 (by decide +kernel)))

theorem holds18_66 : Block.ok 20 data18_66 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S004.data0_11 3043 957) (Block.part Edge20S014S005.data0_0 0 2559))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S004.holds0_11 3043 957 (by decide +kernel)) (Block.ok.part Edge20S014S005.holds0_0 0 2559 (by decide +kernel)))

theorem holds18_65 : Block.ok 20 data18_65 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S004.data0_10 3477 523) (Block.part Edge20S014S004.data0_11 0 3043))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S004.holds0_10 3477 523 (by decide +kernel)) (Block.ok.part Edge20S014S004.holds0_11 0 3043 (by decide +kernel)))

theorem holds18_64 : Block.ok 20 data18_64 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S004.data0_9 3892 108) (Block.part Edge20S014S004.data0_10 0 3477))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S004.holds0_9 3892 108 (by decide +kernel)) (Block.ok.part Edge20S014S004.holds0_10 0 3477 (by decide +kernel)))

theorem holds18_63 : Block.ok 20 data18_63 :=
  Block.pass (b := (Block.part Edge20S014S004.data0_9 265 3627)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S014S004.holds0_9 265 3627 (by decide +kernel))

theorem holds18_62 : Block.ok 20 data18_62 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S004.data0_8 678 3322) (Block.part Edge20S014S004.data0_9 0 265))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S004.holds0_8 678 3322 (by decide +kernel)) (Block.ok.part Edge20S014S004.holds0_9 0 265 (by decide +kernel)))

theorem holds18_61 : Block.ok 20 data18_61 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S004.data0_7 937 3063) (Block.part Edge20S014S004.data0_8 0 678))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S004.holds0_7 937 3063 (by decide +kernel)) (Block.ok.part Edge20S014S004.holds0_8 0 678 (by decide +kernel)))

theorem holds18_60 : Block.ok 20 data18_60 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S004.data0_6 1013 2986) (Block.part Edge20S014S004.data0_7 0 937))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S004.holds0_6 1013 2986 (by decide +kernel)) (Block.ok.part Edge20S014S004.holds0_7 0 937 (by decide +kernel)))

theorem holds18_59 : Block.ok 20 data18_59 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S004.data0_5 1115 2885) (Block.part Edge20S014S004.data0_6 0 1013))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S004.holds0_5 1115 2885 (by decide +kernel)) (Block.ok.part Edge20S014S004.holds0_6 0 1013 (by decide +kernel)))

theorem holds18_58 : Block.ok 20 data18_58 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S004.data0_4 1205 2795) (Block.part Edge20S014S004.data0_5 0 1115))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S004.holds0_4 1205 2795 (by decide +kernel)) (Block.ok.part Edge20S014S004.holds0_5 0 1115 (by decide +kernel)))

theorem holds18_57 : Block.ok 20 data18_57 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S004.data0_3 1246 2754) (Block.part Edge20S014S004.data0_4 0 1205))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S004.holds0_3 1246 2754 (by decide +kernel)) (Block.ok.part Edge20S014S004.holds0_4 0 1205 (by decide +kernel)))

theorem holds18_56 : Block.ok 20 data18_56 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S004.data0_2 1205 2795) (Block.part Edge20S014S004.data0_3 0 1246))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S004.holds0_2 1205 2795 (by decide +kernel)) (Block.ok.part Edge20S014S004.holds0_3 0 1246 (by decide +kernel)))

theorem holds18_55 : Block.ok 20 data18_55 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S004.data0_1 1143 2857) (Block.part Edge20S014S004.data0_2 0 1205))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S004.holds0_1 1143 2857 (by decide +kernel)) (Block.ok.part Edge20S014S004.holds0_2 0 1205 (by decide +kernel)))

theorem holds18_54 : Block.ok 20 data18_54 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S004.data0_0 1135 2864) (Block.part Edge20S014S004.data0_1 0 1143))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S004.holds0_0 1135 2864 (by decide +kernel)) (Block.ok.part Edge20S014S004.holds0_1 0 1143 (by decide +kernel)))

theorem holds18_53 : Block.ok 20 data18_53 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S003.data0_11 1232 2768) (Block.part Edge20S014S004.data0_0 0 1135))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S003.holds0_11 1232 2768 (by decide +kernel)) (Block.ok.part Edge20S014S004.holds0_0 0 1135 (by decide +kernel)))

theorem holds18_52 : Block.ok 20 data18_52 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S003.data0_10 1302 2698) (Block.part Edge20S014S003.data0_11 0 1232))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S003.holds0_10 1302 2698 (by decide +kernel)) (Block.ok.part Edge20S014S003.holds0_11 0 1232 (by decide +kernel)))

theorem holds18_51 : Block.ok 20 data18_51 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S003.data0_9 1403 2597) (Block.part Edge20S014S003.data0_10 0 1302))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S003.holds0_9 1403 2597 (by decide +kernel)) (Block.ok.part Edge20S014S003.holds0_10 0 1302 (by decide +kernel)))

theorem holds18_50 : Block.ok 20 data18_50 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S003.data0_8 1636 2364) (Block.part Edge20S014S003.data0_9 0 1403))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S003.holds0_8 1636 2364 (by decide +kernel)) (Block.ok.part Edge20S014S003.holds0_9 0 1403 (by decide +kernel)))

theorem holds18_49 : Block.ok 20 data18_49 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S003.data0_7 1906 2094) (Block.part Edge20S014S003.data0_8 0 1636))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S003.holds0_7 1906 2094 (by decide +kernel)) (Block.ok.part Edge20S014S003.holds0_8 0 1636 (by decide +kernel)))

theorem holds18_48 : Block.ok 20 data18_48 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S003.data0_6 2251 1749) (Block.part Edge20S014S003.data0_7 0 1906))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S003.holds0_6 2251 1749 (by decide +kernel)) (Block.ok.part Edge20S014S003.holds0_7 0 1906 (by decide +kernel)))

theorem holds18_47 : Block.ok 20 data18_47 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S003.data0_5 2485 1515) (Block.part Edge20S014S003.data0_6 0 2251))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S003.holds0_5 2485 1515 (by decide +kernel)) (Block.ok.part Edge20S014S003.holds0_6 0 2251 (by decide +kernel)))

theorem holds18_46 : Block.ok 20 data18_46 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S003.data0_4 2617 1383) (Block.part Edge20S014S003.data0_5 0 2485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S003.holds0_4 2617 1383 (by decide +kernel)) (Block.ok.part Edge20S014S003.holds0_5 0 2485 (by decide +kernel)))

theorem holds18_45 : Block.ok 20 data18_45 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S003.data0_3 2704 1296) (Block.part Edge20S014S003.data0_4 0 2617))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S003.holds0_3 2704 1296 (by decide +kernel)) (Block.ok.part Edge20S014S003.holds0_4 0 2617 (by decide +kernel)))

theorem holds18_44 : Block.ok 20 data18_44 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S003.data0_2 2885 1115) (Block.part Edge20S014S003.data0_3 0 2704))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S003.holds0_2 2885 1115 (by decide +kernel)) (Block.ok.part Edge20S014S003.holds0_3 0 2704 (by decide +kernel)))

theorem holds18_43 : Block.ok 20 data18_43 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S003.data0_1 3303 697) (Block.part Edge20S014S003.data0_2 0 2885))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S003.holds0_1 3303 697 (by decide +kernel)) (Block.ok.part Edge20S014S003.holds0_2 0 2885 (by decide +kernel)))

theorem holds18_42 : Block.ok 20 data18_42 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S003.data0_0 3703 296) (Block.part Edge20S014S003.data0_1 0 3303))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S003.holds0_0 3703 296 (by decide +kernel)) (Block.ok.part Edge20S014S003.holds0_1 0 3303 (by decide +kernel)))

theorem holds18_41 : Block.ok 20 data18_41 :=
  Block.pass (b := (Block.part Edge20S014S003.data0_0 204 3499)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge20S014S003.holds0_0 204 3499 (by decide +kernel))

theorem holds18_40 : Block.ok 20 data18_40 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S002.data0_11 639 3361) (Block.part Edge20S014S003.data0_0 0 204))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S002.holds0_11 639 3361 (by decide +kernel)) (Block.ok.part Edge20S014S003.holds0_0 0 204 (by decide +kernel)))

theorem holds18_39 : Block.ok 20 data18_39 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S002.data0_10 1043 2957) (Block.part Edge20S014S002.data0_11 0 639))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S002.holds0_10 1043 2957 (by decide +kernel)) (Block.ok.part Edge20S014S002.holds0_11 0 639 (by decide +kernel)))

theorem holds18_38 : Block.ok 20 data18_38 :=
  Block.pass (b := (Block.add (Block.part Edge20S014S002.data0_9 1586 2414) (Block.part Edge20S014S002.data0_10 0 1043))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge20S014S002.holds0_9 1586 2414 (by decide +kernel)) (Block.ok.part Edge20S014S002.holds0_10 0 1043 (by decide +kernel)))
