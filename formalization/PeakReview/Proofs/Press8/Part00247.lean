module

public import PeakReview.Proofs.Press8.Part00241

/-! Terminal root 8. The kernel checks every transition on 145,188 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds31_20 : Block.ok 8 data31_20 :=
  Block.pass (b := (Block.add (Block.part data32_23 2972 1076) (Block.part data32_24 0 3917))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_23 2972 1076 (by decide +kernel)) (Block.ok.part holds32_24 0 3917 (by decide +kernel)))

theorem holds31_19 : Block.ok 8 data31_19 :=
  Block.pass (b := (Block.add (Block.part data32_22 2100 1948) (Block.part data32_23 0 2972))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_22 2100 1948 (by decide +kernel)) (Block.ok.part holds32_23 0 2972 (by decide +kernel)))

theorem holds31_18 : Block.ok 8 data31_18 :=
  Block.pass (b := (Block.add (Block.part data32_21 1269 2780) (Block.part data32_22 0 2100))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_21 1269 2780 (by decide +kernel)) (Block.ok.part holds32_22 0 2100 (by decide +kernel)))

theorem holds31_17 : Block.ok 8 data31_17 :=
  Block.pass (b := (Block.add (Block.part data32_20 466 3582) (Block.part data32_21 0 1269))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_20 466 3582 (by decide +kernel)) (Block.ok.part holds32_21 0 1269 (by decide +kernel)))

theorem holds31_16 : Block.ok 8 data31_16 :=
  Block.pass (b := (Block.add (Block.part data32_18 3674 374) (Block.add data32_19 (Block.part data32_20 0 466)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_18 3674 374 (by decide +kernel)) (Block.ok.add holds32_19 (Block.ok.part holds32_20 0 466 (by decide +kernel))))

theorem holds31_15 : Block.ok 8 data31_15 :=
  Block.pass (b := (Block.add (Block.part data32_17 2883 1166) (Block.part data32_18 0 3674))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_17 2883 1166 (by decide +kernel)) (Block.ok.part holds32_18 0 3674 (by decide +kernel)))

theorem holds31_14 : Block.ok 8 data31_14 :=
  Block.pass (b := (Block.add (Block.part data32_16 2226 1822) (Block.part data32_17 0 2883))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_16 2226 1822 (by decide +kernel)) (Block.ok.part holds32_17 0 2883 (by decide +kernel)))

theorem holds31_13 : Block.ok 8 data31_13 :=
  Block.pass (b := (Block.add (Block.part data32_15 1560 2488) (Block.part data32_16 0 2226))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_15 1560 2488 (by decide +kernel)) (Block.ok.part holds32_16 0 2226 (by decide +kernel)))

theorem holds31_12 : Block.ok 8 data31_12 :=
  Block.pass (b := (Block.add (Block.part data32_14 840 3209) (Block.part data32_15 0 1560))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_14 840 3209 (by decide +kernel)) (Block.ok.part holds32_15 0 1560 (by decide +kernel)))

theorem holds31_11 : Block.ok 8 data31_11 :=
  Block.pass (b := (Block.add (Block.part data32_12 4002 47) (Block.add data32_13 (Block.part data32_14 0 840)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_12 4002 47 (by decide +kernel)) (Block.ok.add holds32_13 (Block.ok.part holds32_14 0 840 (by decide +kernel))))

theorem holds31_10 : Block.ok 8 data31_10 :=
  Block.pass (b := (Block.add (Block.part data32_11 3135 913) (Block.part data32_12 0 4002))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_11 3135 913 (by decide +kernel)) (Block.ok.part holds32_12 0 4002 (by decide +kernel)))

theorem holds31_9 : Block.ok 8 data31_9 :=
  Block.pass (b := (Block.add (Block.part data32_10 2401 1647) (Block.part data32_11 0 3135))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_10 2401 1647 (by decide +kernel)) (Block.ok.part holds32_11 0 3135 (by decide +kernel)))

theorem holds31_8 : Block.ok 8 data31_8 :=
  Block.pass (b := (Block.add (Block.part data32_9 1680 2369) (Block.part data32_10 0 2401))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_9 1680 2369 (by decide +kernel)) (Block.ok.part holds32_10 0 2401 (by decide +kernel)))

theorem holds31_7 : Block.ok 8 data31_7 :=
  Block.pass (b := (Block.add (Block.part data32_8 903 3145) (Block.part data32_9 0 1680))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_8 903 3145 (by decide +kernel)) (Block.ok.part holds32_9 0 1680 (by decide +kernel)))

theorem holds31_6 : Block.ok 8 data31_6 :=
  Block.pass (b := (Block.add (Block.part data32_7 169 3880) (Block.part data32_8 0 903))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_7 169 3880 (by decide +kernel)) (Block.ok.part holds32_8 0 903 (by decide +kernel)))

theorem holds31_5 : Block.ok 8 data31_5 :=
  Block.pass (b := (Block.add (Block.part data32_5 3420 628) (Block.add data32_6 (Block.part data32_7 0 169)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_5 3420 628 (by decide +kernel)) (Block.ok.add holds32_6 (Block.ok.part holds32_7 0 169 (by decide +kernel))))

theorem holds31_4 : Block.ok 8 data31_4 :=
  Block.pass (b := (Block.add (Block.part data32_4 2618 1431) (Block.part data32_5 0 3420))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_4 2618 1431 (by decide +kernel)) (Block.ok.part holds32_5 0 3420 (by decide +kernel)))

theorem holds31_3 : Block.ok 8 data31_3 :=
  Block.pass (b := (Block.add (Block.part data32_3 1926 2122) (Block.part data32_4 0 2618))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_3 1926 2122 (by decide +kernel)) (Block.ok.part holds32_4 0 2618 (by decide +kernel)))

theorem holds31_2 : Block.ok 8 data31_2 :=
  Block.pass (b := (Block.add (Block.part data32_2 1281 2768) (Block.part data32_3 0 1926))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_2 1281 2768 (by decide +kernel)) (Block.ok.part holds32_3 0 1926 (by decide +kernel)))

theorem holds31_1 : Block.ok 8 data31_1 :=
  Block.pass (b := (Block.add (Block.part data32_1 609 3439) (Block.part data32_2 0 1281))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_1 609 3439 (by decide +kernel)) (Block.ok.part holds32_2 0 1281 (by decide +kernel)))

theorem holds31_0 : Block.ok 8 data31_0 :=
  Block.pass (b := (Block.add data32_0 (Block.part data32_1 0 609))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add holds32_0 (Block.ok.part holds32_1 0 609 (by decide +kernel)))

theorem holds30_50 : Block.ok 8 data30_50 :=
  Block.pass (b := (Block.add (Block.part data31_59 3533 512) data31_60)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_59 3533 512 (by decide +kernel)) holds31_60)

theorem holds30_49 : Block.ok 8 data30_49 :=
  Block.pass (b := (Block.add (Block.part data31_58 2765 1280) (Block.part data31_59 0 3533))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_58 2765 1280 (by decide +kernel)) (Block.ok.part holds31_59 0 3533 (by decide +kernel)))

theorem holds30_48 : Block.ok 8 data30_48 :=
  Block.pass (b := (Block.add (Block.part data31_57 1943 2102) (Block.part data31_58 0 2765))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_57 1943 2102 (by decide +kernel)) (Block.ok.part holds31_58 0 2765 (by decide +kernel)))

theorem holds30_47 : Block.ok 8 data30_47 :=
  Block.pass (b := (Block.add (Block.part data31_56 1035 3010) (Block.part data31_57 0 1943))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_56 1035 3010 (by decide +kernel)) (Block.ok.part holds31_57 0 1943 (by decide +kernel)))

theorem holds30_46 : Block.ok 8 data30_46 :=
  Block.pass (b := (Block.add (Block.part data31_54 4010 36) (Block.add data31_55 (Block.part data31_56 0 1035)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_54 4010 36 (by decide +kernel)) (Block.ok.add holds31_55 (Block.ok.part holds31_56 0 1035 (by decide +kernel))))

theorem holds30_45 : Block.ok 8 data30_45 :=
  Block.pass (b := (Block.add (Block.part data31_53 3158 887) (Block.part data31_54 0 4010))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_53 3158 887 (by decide +kernel)) (Block.ok.part holds31_54 0 4010 (by decide +kernel)))

theorem holds30_44 : Block.ok 8 data30_44 :=
  Block.pass (b := (Block.add (Block.part data31_52 2325 1720) (Block.part data31_53 0 3158))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_52 2325 1720 (by decide +kernel)) (Block.ok.part holds31_53 0 3158 (by decide +kernel)))

theorem holds30_43 : Block.ok 8 data30_43 :=
  Block.pass (b := (Block.add (Block.part data31_51 1378 2667) (Block.part data31_52 0 2325))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_51 1378 2667 (by decide +kernel)) (Block.ok.part holds31_52 0 2325 (by decide +kernel)))

theorem holds30_42 : Block.ok 8 data30_42 :=
  Block.pass (b := (Block.add (Block.part data31_50 443 3602) (Block.part data31_51 0 1378))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_50 443 3602 (by decide +kernel)) (Block.ok.part holds31_51 0 1378 (by decide +kernel)))

theorem holds30_41 : Block.ok 8 data30_41 :=
  Block.pass (b := (Block.add (Block.part data31_48 3484 561) (Block.add data31_49 (Block.part data31_50 0 443)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_48 3484 561 (by decide +kernel)) (Block.ok.add holds31_49 (Block.ok.part holds31_50 0 443 (by decide +kernel))))

theorem holds30_40 : Block.ok 8 data30_40 :=
  Block.pass (b := (Block.add (Block.part data31_47 2611 1435) (Block.part data31_48 0 3484))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_47 2611 1435 (by decide +kernel)) (Block.ok.part holds31_48 0 3484 (by decide +kernel)))

theorem holds30_39 : Block.ok 8 data30_39 :=
  Block.pass (b := (Block.add (Block.part data31_46 1642 2403) (Block.part data31_47 0 2611))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_46 1642 2403 (by decide +kernel)) (Block.ok.part holds31_47 0 2611 (by decide +kernel)))

theorem holds30_38 : Block.ok 8 data30_38 :=
  Block.pass (b := (Block.add (Block.part data31_45 384 3661) (Block.part data31_46 0 1642))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_45 384 3661 (by decide +kernel)) (Block.ok.part holds31_46 0 1642 (by decide +kernel)))

theorem holds30_37 : Block.ok 8 data30_37 :=
  Block.pass (b := (Block.add (Block.part data31_43 3379 666) (Block.add data31_44 (Block.part data31_45 0 384)))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_43 3379 666 (by decide +kernel)) (Block.ok.add holds31_44 (Block.ok.part holds31_45 0 384 (by decide +kernel))))

theorem holds30_36 : Block.ok 8 data30_36 :=
  Block.pass (b := (Block.add (Block.part data31_42 2357 1688) (Block.part data31_43 0 3379))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_42 2357 1688 (by decide +kernel)) (Block.ok.part holds31_43 0 3379 (by decide +kernel)))
