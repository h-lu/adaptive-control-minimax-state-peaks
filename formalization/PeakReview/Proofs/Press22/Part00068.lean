module

public import PeakReview.Proofs.Press22.Part00062

/-! Terminal root 22. The kernel checks every transition on 145,266 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds31_58 : Block.ok 22 data31_58 :=
  Block.pass (b := (Block.add (Block.part data32_57 2660 1396) (Block.part data32_58 0 2358))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_57 2660 1396 (by decide +kernel)) (Block.ok.part holds32_58 0 2358 (by decide +kernel)))

theorem holds31_57 : Block.ok 22 data31_57 :=
  Block.pass (b := (Block.add (Block.part data32_56 2917 1138) (Block.part data32_57 0 2660))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_56 2917 1138 (by decide +kernel)) (Block.ok.part holds32_57 0 2660 (by decide +kernel)))

theorem holds31_56 : Block.ok 22 data31_56 :=
  Block.pass (b := (Block.add (Block.part data32_55 3263 792) (Block.part data32_56 0 2917))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_55 3263 792 (by decide +kernel)) (Block.ok.part holds32_56 0 2917 (by decide +kernel)))

theorem holds31_55 : Block.ok 22 data31_55 :=
  Block.pass (b := (Block.add (Block.part data32_54 3624 432) (Block.part data32_55 0 3263))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_54 3624 432 (by decide +kernel)) (Block.ok.part holds32_55 0 3263 (by decide +kernel)))

theorem holds31_54 : Block.ok 22 data31_54 :=
  Block.pass (b := (Block.add (Block.part data32_53 3867 188) (Block.part data32_54 0 3624))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_53 3867 188 (by decide +kernel)) (Block.ok.part holds32_54 0 3624 (by decide +kernel)))

theorem holds31_53 : Block.ok 22 data31_53 :=
  Block.pass (b := (Block.part data32_53 46 3821)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_53 46 3821 (by decide +kernel))

theorem holds31_52 : Block.ok 22 data31_52 :=
  Block.pass (b := (Block.add (Block.part data32_52 164 3892) (Block.part data32_53 0 46))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_52 164 3892 (by decide +kernel)) (Block.ok.part holds32_53 0 46 (by decide +kernel)))

theorem holds31_51 : Block.ok 22 data31_51 :=
  Block.pass (b := (Block.add (Block.part data32_51 169 3886) (Block.part data32_52 0 164))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_51 169 3886 (by decide +kernel)) (Block.ok.part holds32_52 0 164 (by decide +kernel)))

theorem holds31_50 : Block.ok 22 data31_50 :=
  Block.pass (b := (Block.add (Block.part data32_50 284 3771) (Block.part data32_51 0 169))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_50 284 3771 (by decide +kernel)) (Block.ok.part holds32_51 0 169 (by decide +kernel)))

theorem holds31_49 : Block.ok 22 data31_49 :=
  Block.pass (b := (Block.add (Block.part data32_49 740 3316) (Block.part data32_50 0 284))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_49 740 3316 (by decide +kernel)) (Block.ok.part holds32_50 0 284 (by decide +kernel)))

theorem holds31_48 : Block.ok 22 data31_48 :=
  Block.pass (b := (Block.add (Block.part data32_48 1467 2588) (Block.part data32_49 0 740))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_48 1467 2588 (by decide +kernel)) (Block.ok.part holds32_49 0 740 (by decide +kernel)))

theorem holds31_47 : Block.ok 22 data31_47 :=
  Block.pass (b := (Block.add (Block.part data32_47 2235 1821) (Block.part data32_48 0 1467))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_47 2235 1821 (by decide +kernel)) (Block.ok.part holds32_48 0 1467 (by decide +kernel)))

theorem holds31_46 : Block.ok 22 data31_46 :=
  Block.pass (b := (Block.add (Block.part data32_46 2891 1164) (Block.part data32_47 0 2235))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_46 2891 1164 (by decide +kernel)) (Block.ok.part holds32_47 0 2235 (by decide +kernel)))

theorem holds31_45 : Block.ok 22 data31_45 :=
  Block.pass (b := (Block.add (Block.part data32_45 3351 704) (Block.part data32_46 0 2891))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_45 3351 704 (by decide +kernel)) (Block.ok.part holds32_46 0 2891 (by decide +kernel)))

theorem holds31_44 : Block.ok 22 data31_44 :=
  Block.pass (b := (Block.add (Block.part data32_44 3847 209) (Block.part data32_45 0 3351))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_44 3847 209 (by decide +kernel)) (Block.ok.part holds32_45 0 3351 (by decide +kernel)))

theorem holds31_43 : Block.ok 22 data31_43 :=
  Block.pass (b := (Block.part data32_44 226 3621)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_44 226 3621 (by decide +kernel))

theorem holds31_42 : Block.ok 22 data31_42 :=
  Block.pass (b := (Block.add (Block.part data32_43 465 3590) (Block.part data32_44 0 226))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_43 465 3590 (by decide +kernel)) (Block.ok.part holds32_44 0 226 (by decide +kernel)))

theorem holds31_41 : Block.ok 22 data31_41 :=
  Block.pass (b := (Block.add (Block.part data32_42 670 3386) (Block.part data32_43 0 465))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_42 670 3386 (by decide +kernel)) (Block.ok.part holds32_43 0 465 (by decide +kernel)))

theorem holds31_40 : Block.ok 22 data31_40 :=
  Block.pass (b := (Block.add (Block.part data32_41 774 3281) (Block.part data32_42 0 670))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_41 774 3281 (by decide +kernel)) (Block.ok.part holds32_42 0 670 (by decide +kernel)))

theorem holds31_39 : Block.ok 22 data31_39 :=
  Block.pass (b := (Block.add (Block.part data32_40 973 3082) (Block.part data32_41 0 774))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_40 973 3082 (by decide +kernel)) (Block.ok.part holds32_41 0 774 (by decide +kernel)))

theorem holds31_38 : Block.ok 22 data31_38 :=
  Block.pass (b := (Block.add (Block.part data32_39 1392 2664) (Block.part data32_40 0 973))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_39 1392 2664 (by decide +kernel)) (Block.ok.part holds32_40 0 973 (by decide +kernel)))

theorem holds31_37 : Block.ok 22 data31_37 :=
  Block.pass (b := (Block.add (Block.part data32_38 1754 2301) (Block.part data32_39 0 1392))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_38 1754 2301 (by decide +kernel)) (Block.ok.part holds32_39 0 1392 (by decide +kernel)))

theorem holds31_36 : Block.ok 22 data31_36 :=
  Block.pass (b := (Block.add (Block.part data32_37 2120 1936) (Block.part data32_38 0 1754))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_37 2120 1936 (by decide +kernel)) (Block.ok.part holds32_38 0 1754 (by decide +kernel)))

theorem holds31_35 : Block.ok 22 data31_35 :=
  Block.pass (b := (Block.add (Block.part data32_36 2312 1743) (Block.part data32_37 0 2120))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_36 2312 1743 (by decide +kernel)) (Block.ok.part holds32_37 0 2120 (by decide +kernel)))

theorem holds31_34 : Block.ok 22 data31_34 :=
  Block.pass (b := (Block.add (Block.part data32_35 2548 1507) (Block.part data32_36 0 2312))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_35 2548 1507 (by decide +kernel)) (Block.ok.part holds32_36 0 2312 (by decide +kernel)))

theorem holds31_33 : Block.ok 22 data31_33 :=
  Block.pass (b := (Block.add (Block.part data32_34 2494 1562) (Block.part data32_35 0 2548))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_34 2494 1562 (by decide +kernel)) (Block.ok.part holds32_35 0 2548 (by decide +kernel)))

theorem holds31_32 : Block.ok 22 data31_32 :=
  Block.pass (b := (Block.add (Block.part data32_33 2410 1645) (Block.part data32_34 0 2494))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_33 2410 1645 (by decide +kernel)) (Block.ok.part holds32_34 0 2494 (by decide +kernel)))

theorem holds31_31 : Block.ok 22 data31_31 :=
  Block.pass (b := (Block.add (Block.part data32_32 2199 1857) (Block.part data32_33 0 2410))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_32 2199 1857 (by decide +kernel)) (Block.ok.part holds32_33 0 2410 (by decide +kernel)))

theorem holds31_30 : Block.ok 22 data31_30 :=
  Block.pass (b := (Block.add (Block.part data32_31 1898 2157) (Block.part data32_32 0 2199))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_31 1898 2157 (by decide +kernel)) (Block.ok.part holds32_32 0 2199 (by decide +kernel)))

theorem holds31_29 : Block.ok 22 data31_29 :=
  Block.pass (b := (Block.add (Block.part data32_30 1613 2442) (Block.part data32_31 0 1898))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_30 1613 2442 (by decide +kernel)) (Block.ok.part holds32_31 0 1898 (by decide +kernel)))

theorem holds31_28 : Block.ok 22 data31_28 :=
  Block.pass (b := (Block.add (Block.part data32_29 1313 2743) (Block.part data32_30 0 1613))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_29 1313 2743 (by decide +kernel)) (Block.ok.part holds32_30 0 1613 (by decide +kernel)))

theorem holds31_27 : Block.ok 22 data31_27 :=
  Block.pass (b := (Block.add (Block.part data32_28 890 3165) (Block.part data32_29 0 1313))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_28 890 3165 (by decide +kernel)) (Block.ok.part holds32_29 0 1313 (by decide +kernel)))

theorem holds31_26 : Block.ok 22 data31_26 :=
  Block.pass (b := (Block.add (Block.part data32_27 614 3442) (Block.part data32_28 0 890))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_27 614 3442 (by decide +kernel)) (Block.ok.part holds32_28 0 890 (by decide +kernel)))

theorem holds31_25 : Block.ok 22 data31_25 :=
  Block.pass (b := (Block.add (Block.part data32_26 294 3761) (Block.part data32_27 0 614))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_26 294 3761 (by decide +kernel)) (Block.ok.part holds32_27 0 614 (by decide +kernel)))

theorem holds31_24 : Block.ok 22 data31_24 :=
  Block.pass (b := (Block.add (Block.part data32_25 103 3952) (Block.part data32_26 0 294))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_25 103 3952 (by decide +kernel)) (Block.ok.part holds32_26 0 294 (by decide +kernel)))

theorem holds31_23 : Block.ok 22 data31_23 :=
  Block.pass (b := (Block.add (Block.part data32_23 3936 119) (Block.add data32_24 (Block.part data32_25 0 103)))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_23 3936 119 (by decide +kernel)) (Block.ok.add holds32_24 (Block.ok.part holds32_25 0 103 (by decide +kernel))))
