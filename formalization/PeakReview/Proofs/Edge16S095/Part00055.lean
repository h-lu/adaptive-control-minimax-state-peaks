module

public import PeakReview.Proofs.Edge16S095.Part00048

/-! Terminal root 16. The kernel checks every transition on 167,525 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S095
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_16 567 3403) (Block.part data20_17 0 370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 567 3403 (by decide +kernel)) (Block.ok.part holds20_17 0 370 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_15 779 3190) (Block.part data20_16 0 567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 779 3190 (by decide +kernel)) (Block.ok.part holds20_16 0 567 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_14 1012 2958) (Block.part data20_15 0 779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1012 2958 (by decide +kernel)) (Block.ok.part holds20_15 0 779 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_13 1323 2647) (Block.part data20_14 0 1012))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1323 2647 (by decide +kernel)) (Block.ok.part holds20_14 0 1012 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_12 1688 2282) (Block.part data20_13 0 1323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1688 2282 (by decide +kernel)) (Block.ok.part holds20_13 0 1323 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_11 1938 2032) (Block.part data20_12 0 1688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 1938 2032 (by decide +kernel)) (Block.ok.part holds20_12 0 1688 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_10 2329 1641) (Block.part data20_11 0 1938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2329 1641 (by decide +kernel)) (Block.ok.part holds20_11 0 1938 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_9 2525 1445) (Block.part data20_10 0 2329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2525 1445 (by decide +kernel)) (Block.ok.part holds20_10 0 2329 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_8 2578 1392) (Block.part data20_9 0 2525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2578 1392 (by decide +kernel)) (Block.ok.part holds20_9 0 2525 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 2427 1543) (Block.part data20_8 0 2578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2427 1543 (by decide +kernel)) (Block.ok.part holds20_8 0 2578 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 2552 1418) (Block.part data20_7 0 2427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2552 1418 (by decide +kernel)) (Block.ok.part holds20_7 0 2427 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 2866 1104) (Block.part data20_6 0 2552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2866 1104 (by decide +kernel)) (Block.ok.part holds20_6 0 2552 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 3241 729) (Block.part data20_5 0 2866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3241 729 (by decide +kernel)) (Block.ok.part holds20_5 0 2866 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 3411 559) (Block.part data20_4 0 3241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 3411 559 (by decide +kernel)) (Block.ok.part holds20_4 0 3241 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 3452 518) (Block.part data20_3 0 3411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 3452 518 (by decide +kernel)) (Block.ok.part holds20_3 0 3411 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3376 594) (Block.part data20_2 0 3452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3376 594 (by decide +kernel)) (Block.ok.part holds20_2 0 3452 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3542 427) (Block.part data20_1 0 3376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3542 427 (by decide +kernel)) (Block.ok.part holds20_1 0 3376 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 3542)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 3542 (by decide +kernel))

theorem holds18_52 : Block.ok 16 data18_52 :=
  Block.pass (b := (Block.add (Block.part data19_57 2996 993) data19_58)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_57 2996 993 (by decide +kernel)) holds19_58)

theorem holds18_51 : Block.ok 16 data18_51 :=
  Block.pass (b := (Block.add (Block.part data19_56 2094 1895) (Block.part data19_57 0 2996))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_56 2094 1895 (by decide +kernel)) (Block.ok.part holds19_57 0 2996 (by decide +kernel)))

theorem holds18_50 : Block.ok 16 data18_50 :=
  Block.pass (b := (Block.add (Block.part data19_55 1167 2821) (Block.part data19_56 0 2094))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_55 1167 2821 (by decide +kernel)) (Block.ok.part holds19_56 0 2094 (by decide +kernel)))

theorem holds18_49 : Block.ok 16 data18_49 :=
  Block.pass (b := (Block.add (Block.part data19_54 232 3757) (Block.part data19_55 0 1167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_54 232 3757 (by decide +kernel)) (Block.ok.part holds19_55 0 1167 (by decide +kernel)))

theorem holds18_48 : Block.ok 16 data18_48 :=
  Block.pass (b := (Block.add (Block.part data19_52 3193 796) (Block.add data19_53 (Block.part data19_54 0 232)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_52 3193 796 (by decide +kernel)) (Block.ok.add holds19_53 (Block.ok.part holds19_54 0 232 (by decide +kernel))))

theorem holds18_47 : Block.ok 16 data18_47 :=
  Block.pass (b := (Block.add (Block.part data19_51 2183 1805) (Block.part data19_52 0 3193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_51 2183 1805 (by decide +kernel)) (Block.ok.part holds19_52 0 3193 (by decide +kernel)))

theorem holds18_46 : Block.ok 16 data18_46 :=
  Block.pass (b := (Block.add (Block.part data19_50 1225 2764) (Block.part data19_51 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_50 1225 2764 (by decide +kernel)) (Block.ok.part holds19_51 0 2183 (by decide +kernel)))

theorem holds18_45 : Block.ok 16 data18_45 :=
  Block.pass (b := (Block.add (Block.part data19_49 351 3638) (Block.part data19_50 0 1225))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_49 351 3638 (by decide +kernel)) (Block.ok.part holds19_50 0 1225 (by decide +kernel)))

theorem holds18_44 : Block.ok 16 data18_44 :=
  Block.pass (b := (Block.add (Block.part data19_47 3407 581) (Block.add data19_48 (Block.part data19_49 0 351)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_47 3407 581 (by decide +kernel)) (Block.ok.add holds19_48 (Block.ok.part holds19_49 0 351 (by decide +kernel))))

theorem holds18_43 : Block.ok 16 data18_43 :=
  Block.pass (b := (Block.add (Block.part data19_46 2772 1217) (Block.part data19_47 0 3407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_46 2772 1217 (by decide +kernel)) (Block.ok.part holds19_47 0 3407 (by decide +kernel)))

theorem holds18_42 : Block.ok 16 data18_42 :=
  Block.pass (b := (Block.add (Block.part data19_45 2095 1894) (Block.part data19_46 0 2772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_45 2095 1894 (by decide +kernel)) (Block.ok.part holds19_46 0 2772 (by decide +kernel)))

theorem holds18_41 : Block.ok 16 data18_41 :=
  Block.pass (b := (Block.add (Block.part data19_44 1390 2598) (Block.part data19_45 0 2095))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_44 1390 2598 (by decide +kernel)) (Block.ok.part holds19_45 0 2095 (by decide +kernel)))

theorem holds18_40 : Block.ok 16 data18_40 :=
  Block.pass (b := (Block.add (Block.part data19_43 541 3448) (Block.part data19_44 0 1390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_43 541 3448 (by decide +kernel)) (Block.ok.part holds19_44 0 1390 (by decide +kernel)))

theorem holds18_39 : Block.ok 16 data18_39 :=
  Block.pass (b := (Block.add (Block.part data19_41 3696 293) (Block.add data19_42 (Block.part data19_43 0 541)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_41 3696 293 (by decide +kernel)) (Block.ok.add holds19_42 (Block.ok.part holds19_43 0 541 (by decide +kernel))))

theorem holds18_38 : Block.ok 16 data18_38 :=
  Block.pass (b := (Block.add (Block.part data19_40 2917 1071) (Block.part data19_41 0 3696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_40 2917 1071 (by decide +kernel)) (Block.ok.part holds19_41 0 3696 (by decide +kernel)))

theorem holds18_37 : Block.ok 16 data18_37 :=
  Block.pass (b := (Block.add (Block.part data19_39 2158 1831) (Block.part data19_40 0 2917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_39 2158 1831 (by decide +kernel)) (Block.ok.part holds19_40 0 2917 (by decide +kernel)))

theorem holds18_36 : Block.ok 16 data18_36 :=
  Block.pass (b := (Block.add (Block.part data19_38 1562 2427) (Block.part data19_39 0 2158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_38 1562 2427 (by decide +kernel)) (Block.ok.part holds19_39 0 2158 (by decide +kernel)))

theorem holds18_35 : Block.ok 16 data18_35 :=
  Block.pass (b := (Block.add (Block.part data19_37 1007 2982) (Block.part data19_38 0 1562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_37 1007 2982 (by decide +kernel)) (Block.ok.part holds19_38 0 1562 (by decide +kernel)))

theorem holds18_34 : Block.ok 16 data18_34 :=
  Block.pass (b := (Block.add (Block.part data19_36 555 3433) (Block.part data19_37 0 1007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_36 555 3433 (by decide +kernel)) (Block.ok.part holds19_37 0 1007 (by decide +kernel)))

theorem holds18_33 : Block.ok 16 data18_33 :=
  Block.pass (b := (Block.add (Block.part data19_35 268 3721) (Block.part data19_36 0 555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_35 268 3721 (by decide +kernel)) (Block.ok.part holds19_36 0 555 (by decide +kernel)))

theorem holds18_32 : Block.ok 16 data18_32 :=
  Block.pass (b := (Block.add (Block.part data19_34 55 3934) (Block.part data19_35 0 268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_34 55 3934 (by decide +kernel)) (Block.ok.part holds19_35 0 268 (by decide +kernel)))

theorem holds18_31 : Block.ok 16 data18_31 :=
  Block.pass (b := (Block.add (Block.part data19_32 3794 195) (Block.add data19_33 (Block.part data19_34 0 55)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_32 3794 195 (by decide +kernel)) (Block.ok.add holds19_33 (Block.ok.part holds19_34 0 55 (by decide +kernel))))

theorem holds18_30 : Block.ok 16 data18_30 :=
  Block.pass (b := (Block.add (Block.part data19_31 3635 354) (Block.part data19_32 0 3794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_31 3635 354 (by decide +kernel)) (Block.ok.part holds19_32 0 3794 (by decide +kernel)))

theorem holds18_29 : Block.ok 16 data18_29 :=
  Block.pass (b := (Block.add (Block.part data19_30 3444 545) (Block.part data19_31 0 3635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_30 3444 545 (by decide +kernel)) (Block.ok.part holds19_31 0 3635 (by decide +kernel)))
