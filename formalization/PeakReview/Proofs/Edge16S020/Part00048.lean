module

public import PeakReview.Proofs.Edge16S020.Part00041

/-! Terminal root 16. The kernel checks every transition on 167,272 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_63 1512 2471) (Block.part data20_64 0 2102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_63 1512 2471 (by decide +kernel)) (Block.ok.part holds20_64 0 2102 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_62 924 3060) (Block.part data20_63 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_62 924 3060 (by decide +kernel)) (Block.ok.part holds20_63 0 1512 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_61 369 3614) (Block.part data20_62 0 924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_61 369 3614 (by decide +kernel)) (Block.ok.part holds20_62 0 924 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_59 3684 299) (Block.add data20_60 (Block.part data20_61 0 369)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 3684 299 (by decide +kernel)) (Block.ok.add holds20_60 (Block.ok.part holds20_61 0 369 (by decide +kernel))))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_58 3058 925) (Block.part data20_59 0 3684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 3058 925 (by decide +kernel)) (Block.ok.part holds20_59 0 3684 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_57 2467 1517) (Block.part data20_58 0 3058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 2467 1517 (by decide +kernel)) (Block.ok.part holds20_58 0 3058 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_56 1857 2126) (Block.part data20_57 0 2467))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 1857 2126 (by decide +kernel)) (Block.ok.part holds20_57 0 2467 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_55 1276 2707) (Block.part data20_56 0 1857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 1276 2707 (by decide +kernel)) (Block.ok.part holds20_56 0 1857 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_54 374 3610) (Block.part data20_55 0 1276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 374 3610 (by decide +kernel)) (Block.ok.part holds20_55 0 1276 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_52 3714 269) (Block.add data20_53 (Block.part data20_54 0 374)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 3714 269 (by decide +kernel)) (Block.ok.add holds20_53 (Block.ok.part holds20_54 0 374 (by decide +kernel))))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_51 3032 952) (Block.part data20_52 0 3714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 3032 952 (by decide +kernel)) (Block.ok.part holds20_52 0 3714 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_50 2288 1695) (Block.part data20_51 0 3032))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 2288 1695 (by decide +kernel)) (Block.ok.part holds20_51 0 3032 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_49 1639 2345) (Block.part data20_50 0 2288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 1639 2345 (by decide +kernel)) (Block.ok.part holds20_50 0 2288 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_48 788 3195) (Block.part data20_49 0 1639))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 788 3195 (by decide +kernel)) (Block.ok.part holds20_49 0 1639 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_47 104 3879) (Block.part data20_48 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 104 3879 (by decide +kernel)) (Block.ok.part holds20_48 0 788 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_45 3556 427) (Block.add data20_46 (Block.part data20_47 0 104)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 3556 427 (by decide +kernel)) (Block.ok.add holds20_46 (Block.ok.part holds20_47 0 104 (by decide +kernel))))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_44 2935 1048) (Block.part data20_45 0 3556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 2935 1048 (by decide +kernel)) (Block.ok.part holds20_45 0 3556 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_43 2223 1761) (Block.part data20_44 0 2935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 2223 1761 (by decide +kernel)) (Block.ok.part holds20_44 0 2935 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_42 1403 2580) (Block.part data20_43 0 2223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 1403 2580 (by decide +kernel)) (Block.ok.part holds20_43 0 2223 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_41 619 3364) (Block.part data20_42 0 1403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 619 3364 (by decide +kernel)) (Block.ok.part holds20_42 0 1403 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_39 3838 145) (Block.add data20_40 (Block.part data20_41 0 619)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 3838 145 (by decide +kernel)) (Block.ok.add holds20_40 (Block.ok.part holds20_41 0 619 (by decide +kernel))))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_38 3188 796) (Block.part data20_39 0 3838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 3188 796 (by decide +kernel)) (Block.ok.part holds20_39 0 3838 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_37 2565 1418) (Block.part data20_38 0 3188))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 2565 1418 (by decide +kernel)) (Block.ok.part holds20_38 0 3188 (by decide +kernel)))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_36 1989 1994) (Block.part data20_37 0 2565))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 1989 1994 (by decide +kernel)) (Block.ok.part holds20_37 0 2565 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_35 1281 2703) (Block.part data20_36 0 1989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 1281 2703 (by decide +kernel)) (Block.ok.part holds20_36 0 1989 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_34 694 3289) (Block.part data20_35 0 1281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 694 3289 (by decide +kernel)) (Block.ok.part holds20_35 0 1281 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_32 3965 19) (Block.add data20_33 (Block.part data20_34 0 694)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_32 3965 19 (by decide +kernel)) (Block.ok.add holds20_33 (Block.ok.part holds20_34 0 694 (by decide +kernel))))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_31 3344 639) (Block.part data20_32 0 3965))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_31 3344 639 (by decide +kernel)) (Block.ok.part holds20_32 0 3965 (by decide +kernel)))

theorem holds19_28 : Block.ok 16 data19_28 :=
  Block.pass (b := (Block.add (Block.part data20_30 2804 1180) (Block.part data20_31 0 3344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_30 2804 1180 (by decide +kernel)) (Block.ok.part holds20_31 0 3344 (by decide +kernel)))

theorem holds19_27 : Block.ok 16 data19_27 :=
  Block.pass (b := (Block.add (Block.part data20_29 2182 1801) (Block.part data20_30 0 2804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_29 2182 1801 (by decide +kernel)) (Block.ok.part holds20_30 0 2804 (by decide +kernel)))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.add (Block.part data20_28 1641 2342) (Block.part data20_29 0 2182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_28 1641 2342 (by decide +kernel)) (Block.ok.part holds20_29 0 2182 (by decide +kernel)))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_27 1066 2918) (Block.part data20_28 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_27 1066 2918 (by decide +kernel)) (Block.ok.part holds20_28 0 1641 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_26 519 3464) (Block.part data20_27 0 1066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_26 519 3464 (by decide +kernel)) (Block.ok.part holds20_27 0 1066 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_25 51 3932) (Block.part data20_26 0 519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_25 51 3932 (by decide +kernel)) (Block.ok.part holds20_26 0 519 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_23 3561 422) (Block.add data20_24 (Block.part data20_25 0 51)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_23 3561 422 (by decide +kernel)) (Block.ok.add holds20_24 (Block.ok.part holds20_25 0 51 (by decide +kernel))))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_22 3010 973) (Block.part data20_23 0 3561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 3010 973 (by decide +kernel)) (Block.ok.part holds20_23 0 3561 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_21 2412 1572) (Block.part data20_22 0 3010))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 2412 1572 (by decide +kernel)) (Block.ok.part holds20_22 0 3010 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_20 1904 2079) (Block.part data20_21 0 2412))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 1904 2079 (by decide +kernel)) (Block.ok.part holds20_21 0 2412 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_19 1318 2666) (Block.part data20_20 0 1904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 1318 2666 (by decide +kernel)) (Block.ok.part holds20_20 0 1904 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_18 670 3313) (Block.part data20_19 0 1318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 670 3313 (by decide +kernel)) (Block.ok.part holds20_19 0 1318 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_17 153 3830) (Block.part data20_18 0 670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 153 3830 (by decide +kernel)) (Block.ok.part holds20_18 0 670 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_15 3676 307) (Block.add data20_16 (Block.part data20_17 0 153)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3676 307 (by decide +kernel)) (Block.ok.add holds20_16 (Block.ok.part holds20_17 0 153 (by decide +kernel))))
