module

public import PeakReview.Proofs.Edge16S081.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,352 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_9 1655 2365) (Block.part data25_10 0 2184))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 1655 2365 (by decide +kernel)) (Block.ok.part holds25_10 0 2184 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_8 1135 2885) (Block.part data25_9 0 1655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 1135 2885 (by decide +kernel)) (Block.ok.part holds25_9 0 1655 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_7 368 3652) (Block.part data25_8 0 1135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 368 3652 (by decide +kernel)) (Block.ok.part holds25_8 0 1135 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_5 3792 227) (Block.add data25_6 (Block.part data25_7 0 368)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 3792 227 (by decide +kernel)) (Block.ok.add holds25_6 (Block.ok.part holds25_7 0 368 (by decide +kernel))))

theorem holds24_5 : Block.ok 16 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_4 3195 825) (Block.part data25_5 0 3792))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 3195 825 (by decide +kernel)) (Block.ok.part holds25_5 0 3792 (by decide +kernel)))

theorem holds24_4 : Block.ok 16 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_3 2759 1261) (Block.part data25_4 0 3195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_3 2759 1261 (by decide +kernel)) (Block.ok.part holds25_4 0 3195 (by decide +kernel)))

theorem holds24_3 : Block.ok 16 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_2 2676 1344) (Block.part data25_3 0 2759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 2676 1344 (by decide +kernel)) (Block.ok.part holds25_3 0 2759 (by decide +kernel)))

theorem holds24_2 : Block.ok 16 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_1 2809 1211) (Block.part data25_2 0 2676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2809 1211 (by decide +kernel)) (Block.ok.part holds25_2 0 2676 (by decide +kernel)))

theorem holds24_1 : Block.ok 16 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_0 3098 921) (Block.part data25_1 0 2809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_0 3098 921 (by decide +kernel)) (Block.ok.part holds25_1 0 2809 (by decide +kernel)))

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 3098)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 3098 (by decide +kernel))

theorem holds23_55 : Block.ok 16 data23_55 :=
  Block.pass (b := (Block.add (Block.part data24_60 3384 611) data24_61)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_60 3384 611 (by decide +kernel)) holds24_61)

theorem holds23_54 : Block.ok 16 data23_54 :=
  Block.pass (b := (Block.add (Block.part data24_59 2820 1176) (Block.part data24_60 0 3384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_59 2820 1176 (by decide +kernel)) (Block.ok.part holds24_60 0 3384 (by decide +kernel)))

theorem holds23_53 : Block.ok 16 data23_53 :=
  Block.pass (b := (Block.add (Block.part data24_58 2219 1776) (Block.part data24_59 0 2820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_58 2219 1776 (by decide +kernel)) (Block.ok.part holds24_59 0 2820 (by decide +kernel)))

theorem holds23_52 : Block.ok 16 data23_52 :=
  Block.pass (b := (Block.add (Block.part data24_57 1655 2341) (Block.part data24_58 0 2219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_57 1655 2341 (by decide +kernel)) (Block.ok.part holds24_58 0 2219 (by decide +kernel)))

theorem holds23_51 : Block.ok 16 data23_51 :=
  Block.pass (b := (Block.add (Block.part data24_56 1031 2964) (Block.part data24_57 0 1655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_56 1031 2964 (by decide +kernel)) (Block.ok.part holds24_57 0 1655 (by decide +kernel)))

theorem holds23_50 : Block.ok 16 data23_50 :=
  Block.pass (b := (Block.add (Block.part data24_55 518 3477) (Block.part data24_56 0 1031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_55 518 3477 (by decide +kernel)) (Block.ok.part holds24_56 0 1031 (by decide +kernel)))

theorem holds23_49 : Block.ok 16 data23_49 :=
  Block.pass (b := (Block.add (Block.part data24_53 3951 44) (Block.add data24_54 (Block.part data24_55 0 518)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_53 3951 44 (by decide +kernel)) (Block.ok.add holds24_54 (Block.ok.part holds24_55 0 518 (by decide +kernel))))

theorem holds23_48 : Block.ok 16 data23_48 :=
  Block.pass (b := (Block.add (Block.part data24_52 3544 452) (Block.part data24_53 0 3951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_52 3544 452 (by decide +kernel)) (Block.ok.part holds24_53 0 3951 (by decide +kernel)))

theorem holds23_47 : Block.ok 16 data23_47 :=
  Block.pass (b := (Block.add (Block.part data24_51 3009 986) (Block.part data24_52 0 3544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_51 3009 986 (by decide +kernel)) (Block.ok.part holds24_52 0 3544 (by decide +kernel)))

theorem holds23_46 : Block.ok 16 data23_46 :=
  Block.pass (b := (Block.add (Block.part data24_50 2436 1560) (Block.part data24_51 0 3009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_50 2436 1560 (by decide +kernel)) (Block.ok.part holds24_51 0 3009 (by decide +kernel)))

theorem holds23_45 : Block.ok 16 data23_45 :=
  Block.pass (b := (Block.add (Block.part data24_49 1930 2065) (Block.part data24_50 0 2436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_49 1930 2065 (by decide +kernel)) (Block.ok.part holds24_50 0 2436 (by decide +kernel)))

theorem holds23_44 : Block.ok 16 data23_44 :=
  Block.pass (b := (Block.add (Block.part data24_48 1477 2518) (Block.part data24_49 0 1930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_48 1477 2518 (by decide +kernel)) (Block.ok.part holds24_49 0 1930 (by decide +kernel)))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part data24_47 941 3055) (Block.part data24_48 0 1477))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_47 941 3055 (by decide +kernel)) (Block.ok.part holds24_48 0 1477 (by decide +kernel)))

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part data24_46 406 3589) (Block.part data24_47 0 941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_46 406 3589 (by decide +kernel)) (Block.ok.part holds24_47 0 941 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part data24_44 3824 171) (Block.add data24_45 (Block.part data24_46 0 406)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_44 3824 171 (by decide +kernel)) (Block.ok.add holds24_45 (Block.ok.part holds24_46 0 406 (by decide +kernel))))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part data24_43 3304 691) (Block.part data24_44 0 3824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_43 3304 691 (by decide +kernel)) (Block.ok.part holds24_44 0 3824 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part data24_42 2888 1108) (Block.part data24_43 0 3304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_42 2888 1108 (by decide +kernel)) (Block.ok.part holds24_43 0 3304 (by decide +kernel)))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part data24_41 2493 1502) (Block.part data24_42 0 2888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_41 2493 1502 (by decide +kernel)) (Block.ok.part holds24_42 0 2888 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part data24_40 2265 1731) (Block.part data24_41 0 2493))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_40 2265 1731 (by decide +kernel)) (Block.ok.part holds24_41 0 2493 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part data24_39 2002 1993) (Block.part data24_40 0 2265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_39 2002 1993 (by decide +kernel)) (Block.ok.part holds24_40 0 2265 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part data24_38 1686 2310) (Block.part data24_39 0 2002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_38 1686 2310 (by decide +kernel)) (Block.ok.part holds24_39 0 2002 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part data24_37 1342 2653) (Block.part data24_38 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_37 1342 2653 (by decide +kernel)) (Block.ok.part holds24_38 0 1686 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part data24_36 1097 2898) (Block.part data24_37 0 1342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_36 1097 2898 (by decide +kernel)) (Block.ok.part holds24_37 0 1342 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part data24_35 673 3323) (Block.part data24_36 0 1097))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_35 673 3323 (by decide +kernel)) (Block.ok.part holds24_36 0 1097 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part data24_34 178 3817) (Block.part data24_35 0 673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_34 178 3817 (by decide +kernel)) (Block.ok.part holds24_35 0 673 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part data24_32 3686 309) (Block.add data24_33 (Block.part data24_34 0 178)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_32 3686 309 (by decide +kernel)) (Block.ok.add holds24_33 (Block.ok.part holds24_34 0 178 (by decide +kernel))))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part data24_31 3016 979) (Block.part data24_32 0 3686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_31 3016 979 (by decide +kernel)) (Block.ok.part holds24_32 0 3686 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part data24_30 2439 1557) (Block.part data24_31 0 3016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_30 2439 1557 (by decide +kernel)) (Block.ok.part holds24_31 0 3016 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_29 1855 2140) (Block.part data24_30 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_29 1855 2140 (by decide +kernel)) (Block.ok.part holds24_30 0 2439 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_28 1307 2689) (Block.part data24_29 0 1855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_28 1307 2689 (by decide +kernel)) (Block.ok.part holds24_29 0 1855 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_27 884 3111) (Block.part data24_28 0 1307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_27 884 3111 (by decide +kernel)) (Block.ok.part holds24_28 0 1307 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_26 394 3602) (Block.part data24_27 0 884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_26 394 3602 (by decide +kernel)) (Block.ok.part holds24_27 0 884 (by decide +kernel)))
