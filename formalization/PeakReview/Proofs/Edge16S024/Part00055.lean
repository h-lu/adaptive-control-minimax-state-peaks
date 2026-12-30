module

public import PeakReview.Proofs.Edge16S024.Part00048

/-! Terminal root 16. The kernel checks every transition on 164,866 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S024
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_14 982 3015) (Block.part data18_15 0 2015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 982 3015 (by decide +kernel)) (Block.ok.part holds18_15 0 2015 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 3820 177) (Block.add data18_13 (Block.part data18_14 0 982)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 3820 177 (by decide +kernel)) (Block.ok.add holds18_13 (Block.ok.part holds18_14 0 982 (by decide +kernel))))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_11 2471 1525) (Block.part data18_12 0 3820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 2471 1525 (by decide +kernel)) (Block.ok.part holds18_12 0 3820 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_10 1205 2792) (Block.part data18_11 0 2471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1205 2792 (by decide +kernel)) (Block.ok.part holds18_11 0 2471 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_9 25 3972) (Block.part data18_10 0 1205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 25 3972 (by decide +kernel)) (Block.ok.part holds18_10 0 1205 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 2811 1186) (Block.add data18_8 (Block.part data18_9 0 25)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 2811 1186 (by decide +kernel)) (Block.ok.add holds18_8 (Block.ok.part holds18_9 0 25 (by decide +kernel))))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 1487 2509) (Block.part data18_7 0 2811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 1487 2509 (by decide +kernel)) (Block.ok.part holds18_7 0 2811 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_5 230 3767) (Block.part data18_6 0 1487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 230 3767 (by decide +kernel)) (Block.ok.part holds18_6 0 1487 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 3166 831) (Block.add data18_4 (Block.part data18_5 0 230)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 3166 831 (by decide +kernel)) (Block.ok.add holds18_4 (Block.ok.part holds18_5 0 230 (by decide +kernel))))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 2124 1872) (Block.part data18_3 0 3166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 2124 1872 (by decide +kernel)) (Block.ok.part holds18_3 0 3166 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1011 2986) (Block.part data18_2 0 2124))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1011 2986 (by decide +kernel)) (Block.ok.part holds18_2 0 2124 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1011 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_24 2832 1114) data17_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2832 1114 (by decide +kernel)) holds17_25)

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 1641 2304) (Block.part data17_24 0 2832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 1641 2304 (by decide +kernel)) (Block.ok.part holds17_24 0 2832 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 385 3561) (Block.part data17_23 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 385 3561 (by decide +kernel)) (Block.ok.part holds17_23 0 1641 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 3089 856) (Block.add data17_21 (Block.part data17_22 0 385)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 3089 856 (by decide +kernel)) (Block.ok.add holds17_21 (Block.ok.part holds17_22 0 385 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 1849 2097) (Block.part data17_20 0 3089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1849 2097 (by decide +kernel)) (Block.ok.part holds17_20 0 3089 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_18 690 3255) (Block.part data17_19 0 1849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 690 3255 (by decide +kernel)) (Block.ok.part holds17_19 0 1849 (by decide +kernel)))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 3497 449) (Block.add data17_17 (Block.part data17_18 0 690)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3497 449 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 690 (by decide +kernel))))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 2381 1564) (Block.part data17_16 0 3497))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2381 1564 (by decide +kernel)) (Block.ok.part holds17_16 0 3497 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_14 1099 2847) (Block.part data17_15 0 2381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 1099 2847 (by decide +kernel)) (Block.ok.part holds17_15 0 2381 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_13 7 3938) (Block.part data17_14 0 1099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 7 3938 (by decide +kernel)) (Block.ok.part holds17_14 0 1099 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 3004 942) (Block.add data17_12 (Block.part data17_13 0 7)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 3004 942 (by decide +kernel)) (Block.ok.add holds17_12 (Block.ok.part holds17_13 0 7 (by decide +kernel))))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 1972 1973) (Block.part data17_11 0 3004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 1972 1973 (by decide +kernel)) (Block.ok.part holds17_11 0 3004 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_9 831 3115) (Block.part data17_10 0 1972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 831 3115 (by decide +kernel)) (Block.ok.part holds17_10 0 1972 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 3589 356) (Block.add data17_8 (Block.part data17_9 0 831)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 3589 356 (by decide +kernel)) (Block.ok.add holds17_8 (Block.ok.part holds17_9 0 831 (by decide +kernel))))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 2287 1659) (Block.part data17_7 0 3589))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 2287 1659 (by decide +kernel)) (Block.ok.part holds17_7 0 3589 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 1025 2920) (Block.part data17_6 0 2287))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 1025 2920 (by decide +kernel)) (Block.ok.part holds17_6 0 2287 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3836 110) (Block.add data17_4 (Block.part data17_5 0 1025)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3836 110 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 1025 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2615 1330) (Block.part data17_3 0 3836))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2615 1330 (by decide +kernel)) (Block.ok.part holds17_3 0 3836 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1455 2491) (Block.part data17_2 0 2615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1455 2491 (by decide +kernel)) (Block.ok.part holds17_2 0 2615 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1455 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 2710 1253) data16_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2710 1253 (by decide +kernel)) holds16_19)

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_17 1512 2451) (Block.part data16_18 0 2710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 1512 2451 (by decide +kernel)) (Block.ok.part holds16_18 0 2710 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_16 95 3868) (Block.part data16_17 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 95 3868 (by decide +kernel)) (Block.ok.part holds16_17 0 1512 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 2893 1070) (Block.add data16_15 (Block.part data16_16 0 95)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 2893 1070 (by decide +kernel)) (Block.ok.add holds16_15 (Block.ok.part holds16_16 0 95 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_13 1710 2253) (Block.part data16_14 0 2893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 1710 2253 (by decide +kernel)) (Block.ok.part holds16_14 0 2893 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 514 3449) (Block.part data16_13 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 514 3449 (by decide +kernel)) (Block.ok.part holds16_13 0 1710 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 3265 698) (Block.add data16_11 (Block.part data16_12 0 514)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 3265 698 (by decide +kernel)) (Block.ok.add holds16_11 (Block.ok.part holds16_12 0 514 (by decide +kernel))))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_9 1909 2054) (Block.part data16_10 0 3265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_9 1909 2054 (by decide +kernel)) (Block.ok.part holds16_10 0 3265 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 669 3294) (Block.part data16_9 0 1909))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 669 3294 (by decide +kernel)) (Block.ok.part holds16_9 0 1909 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 3278 685) (Block.add data16_7 (Block.part data16_8 0 669)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 3278 685 (by decide +kernel)) (Block.ok.add holds16_7 (Block.ok.part holds16_8 0 669 (by decide +kernel))))
