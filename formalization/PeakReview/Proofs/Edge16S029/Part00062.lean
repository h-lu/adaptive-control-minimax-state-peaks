module

public import PeakReview.Proofs.Edge16S029.Part00055

/-! Terminal root 16. The kernel checks every transition on 168,956 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_21 472 3505) (Block.part data20_22 0 759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 472 3505 (by decide +kernel)) (Block.ok.part holds20_22 0 759 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_20 247 3730) (Block.part data20_21 0 472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 247 3730 (by decide +kernel)) (Block.ok.part holds20_21 0 472 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_19 54 3924) (Block.part data20_20 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 54 3924 (by decide +kernel)) (Block.ok.part holds20_20 0 247 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_17 3693 284) (Block.add data20_18 (Block.part data20_19 0 54)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 3693 284 (by decide +kernel)) (Block.ok.add holds20_18 (Block.ok.part holds20_19 0 54 (by decide +kernel))))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_16 3383 594) (Block.part data20_17 0 3693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 3383 594 (by decide +kernel)) (Block.ok.part holds20_17 0 3693 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_15 3216 762) (Block.part data20_16 0 3383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3216 762 (by decide +kernel)) (Block.ok.part holds20_16 0 3383 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_14 2974 1003) (Block.part data20_15 0 3216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 2974 1003 (by decide +kernel)) (Block.ok.part holds20_15 0 3216 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_13 2609 1368) (Block.part data20_14 0 2974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2609 1368 (by decide +kernel)) (Block.ok.part holds20_14 0 2974 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_12 2454 1523) (Block.part data20_13 0 2609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2454 1523 (by decide +kernel)) (Block.ok.part holds20_13 0 2609 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_11 2312 1666) (Block.part data20_12 0 2454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2312 1666 (by decide +kernel)) (Block.ok.part holds20_12 0 2454 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_10 2218 1759) (Block.part data20_11 0 2312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2218 1759 (by decide +kernel)) (Block.ok.part holds20_11 0 2312 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_9 2021 1956) (Block.part data20_10 0 2218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2021 1956 (by decide +kernel)) (Block.ok.part holds20_10 0 2218 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_8 1955 2022) (Block.part data20_9 0 2021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1955 2022 (by decide +kernel)) (Block.ok.part holds20_9 0 2021 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_7 1683 2295) (Block.part data20_8 0 1955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1683 2295 (by decide +kernel)) (Block.ok.part holds20_8 0 1955 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_6 1306 2671) (Block.part data20_7 0 1683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1306 2671 (by decide +kernel)) (Block.ok.part holds20_7 0 1683 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_5 1013 2964) (Block.part data20_6 0 1306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1013 2964 (by decide +kernel)) (Block.ok.part holds20_6 0 1306 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_4 747 3230) (Block.part data20_5 0 1013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 747 3230 (by decide +kernel)) (Block.ok.part holds20_5 0 1013 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_3 472 3506) (Block.part data20_4 0 747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 472 3506 (by decide +kernel)) (Block.ok.part holds20_4 0 747 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_2 262 3715) (Block.part data20_3 0 472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 262 3715 (by decide +kernel)) (Block.ok.part holds20_3 0 472 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_1 45 3932) (Block.part data20_2 0 262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 45 3932 (by decide +kernel)) (Block.ok.part holds20_2 0 262 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.add data20_0 (Block.part data20_1 0 45))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds20_0 (Block.ok.part holds20_1 0 45 (by decide +kernel)))

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_60 3118 904) data19_61)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_60 3118 904 (by decide +kernel)) holds19_61)

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_59 2203 1818) (Block.part data19_60 0 3118))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_59 2203 1818 (by decide +kernel)) (Block.ok.part holds19_60 0 3118 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_58 1323 2699) (Block.part data19_59 0 2203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_58 1323 2699 (by decide +kernel)) (Block.ok.part holds19_59 0 2203 (by decide +kernel)))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_57 481 3540) (Block.part data19_58 0 1323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 481 3540 (by decide +kernel)) (Block.ok.part holds19_58 0 1323 (by decide +kernel)))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_55 3520 501) (Block.add data19_56 (Block.part data19_57 0 481)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 3520 501 (by decide +kernel)) (Block.ok.add holds19_56 (Block.ok.part holds19_57 0 481 (by decide +kernel))))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_54 2472 1550) (Block.part data19_55 0 3520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 2472 1550 (by decide +kernel)) (Block.ok.part holds19_55 0 3520 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_53 1579 2443) (Block.part data19_54 0 2472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_53 1579 2443 (by decide +kernel)) (Block.ok.part holds19_54 0 2472 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_52 688 3333) (Block.part data19_53 0 1579))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 688 3333 (by decide +kernel)) (Block.ok.part holds19_53 0 1579 (by decide +kernel)))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_50 3897 124) (Block.add data19_51 (Block.part data19_52 0 688)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 3897 124 (by decide +kernel)) (Block.ok.add holds19_51 (Block.ok.part holds19_52 0 688 (by decide +kernel))))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_49 3013 1009) (Block.part data19_50 0 3897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 3013 1009 (by decide +kernel)) (Block.ok.part holds19_50 0 3897 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_48 2208 1813) (Block.part data19_49 0 3013))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_48 2208 1813 (by decide +kernel)) (Block.ok.part holds19_49 0 3013 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_47 1320 2702) (Block.part data19_48 0 2208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 1320 2702 (by decide +kernel)) (Block.ok.part holds19_48 0 2208 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_46 503 3519) (Block.part data19_47 0 1320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 503 3519 (by decide +kernel)) (Block.ok.part holds19_47 0 1320 (by decide +kernel)))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_44 3620 402) (Block.add data19_45 (Block.part data19_46 0 503)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 3620 402 (by decide +kernel)) (Block.ok.add holds19_45 (Block.ok.part holds19_46 0 503 (by decide +kernel))))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_43 2633 1388) (Block.part data19_44 0 3620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 2633 1388 (by decide +kernel)) (Block.ok.part holds19_44 0 3620 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_42 1671 2351) (Block.part data19_43 0 2633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_42 1671 2351 (by decide +kernel)) (Block.ok.part holds19_43 0 2633 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_41 646 3375) (Block.part data19_42 0 1671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 646 3375 (by decide +kernel)) (Block.ok.part holds19_42 0 1671 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_39 3760 261) (Block.add data19_40 (Block.part data19_41 0 646)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 3760 261 (by decide +kernel)) (Block.ok.add holds19_40 (Block.ok.part holds19_41 0 646 (by decide +kernel))))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_38 2863 1159) (Block.part data19_39 0 3760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 2863 1159 (by decide +kernel)) (Block.ok.part holds19_39 0 3760 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_37 2064 1958) (Block.part data19_38 0 2863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 2064 1958 (by decide +kernel)) (Block.ok.part holds19_38 0 2863 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_36 1300 2721) (Block.part data19_37 0 2064))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 1300 2721 (by decide +kernel)) (Block.ok.part holds19_37 0 2064 (by decide +kernel)))
