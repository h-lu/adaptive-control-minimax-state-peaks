module

public import PeakReview.Proofs.Edge16S034.Part00041

/-! Terminal root 16. The kernel checks every transition on 167,985 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S034
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_16 458 3569) (Block.part data22_17 0 235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 458 3569 (by decide +kernel)) (Block.ok.part holds22_17 0 235 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_15 806 3220) (Block.part data22_16 0 458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 806 3220 (by decide +kernel)) (Block.ok.part holds22_16 0 458 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_14 1207 2820) (Block.part data22_15 0 806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1207 2820 (by decide +kernel)) (Block.ok.part holds22_15 0 806 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_13 1604 2422) (Block.part data22_14 0 1207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 1604 2422 (by decide +kernel)) (Block.ok.part holds22_14 0 1207 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_12 2076 1951) (Block.part data22_13 0 1604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2076 1951 (by decide +kernel)) (Block.ok.part holds22_13 0 1604 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_11 2466 1560) (Block.part data22_12 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 2466 1560 (by decide +kernel)) (Block.ok.part holds22_12 0 2076 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_10 2787 1240) (Block.part data22_11 0 2466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 2787 1240 (by decide +kernel)) (Block.ok.part holds22_11 0 2466 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 3075 951) (Block.part data22_10 0 2787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 3075 951 (by decide +kernel)) (Block.ok.part holds22_10 0 2787 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 3419 608) (Block.part data22_9 0 3075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3419 608 (by decide +kernel)) (Block.ok.part holds22_9 0 3075 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 3730 296) (Block.part data22_8 0 3419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 3730 296 (by decide +kernel)) (Block.ok.part holds22_8 0 3419 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.part data22_7 122 3608)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 122 3608 (by decide +kernel))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 486 3541) (Block.part data22_7 0 122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 486 3541 (by decide +kernel)) (Block.ok.part holds22_7 0 122 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 850 3176) (Block.part data22_6 0 486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 850 3176 (by decide +kernel)) (Block.ok.part holds22_6 0 486 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1236 2791) (Block.part data22_5 0 850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1236 2791 (by decide +kernel)) (Block.ok.part holds22_5 0 850 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 1613 2413) (Block.part data22_4 0 1236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1613 2413 (by decide +kernel)) (Block.ok.part holds22_4 0 1236 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2059 1968) (Block.part data22_3 0 1613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2059 1968 (by decide +kernel)) (Block.ok.part holds22_3 0 1613 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2664 1362) (Block.part data22_2 0 2059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2664 1362 (by decide +kernel)) (Block.ok.part holds22_2 0 2059 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3369 657) (Block.part data22_1 0 2664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3369 657 (by decide +kernel)) (Block.ok.part holds22_1 0 2664 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3369)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3369 (by decide +kernel))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.part data21_43 772 3213)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_43 772 3213 (by decide +kernel))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_42 1544 2440) (Block.part data21_43 0 772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 1544 2440 (by decide +kernel)) (Block.ok.part holds21_43 0 772 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_41 2142 1842) (Block.part data21_42 0 1544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 2142 1842 (by decide +kernel)) (Block.ok.part holds21_42 0 1544 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_40 2650 1334) (Block.part data21_41 0 2142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 2650 1334 (by decide +kernel)) (Block.ok.part holds21_41 0 2142 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_39 3216 768) (Block.part data21_40 0 2650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 3216 768 (by decide +kernel)) (Block.ok.part holds21_40 0 2650 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_38 3711 273) (Block.part data21_39 0 3216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 3711 273 (by decide +kernel)) (Block.ok.part holds21_39 0 3216 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.part data21_38 11 3700)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_38 11 3700 (by decide +kernel))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_37 354 3630) (Block.part data21_38 0 11))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 354 3630 (by decide +kernel)) (Block.ok.part holds21_38 0 11 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_36 781 3204) (Block.part data21_37 0 354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 781 3204 (by decide +kernel)) (Block.ok.part holds21_37 0 354 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_35 1218 2766) (Block.part data21_36 0 781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 1218 2766 (by decide +kernel)) (Block.ok.part holds21_36 0 781 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_34 1491 2493) (Block.part data21_35 0 1218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 1491 2493 (by decide +kernel)) (Block.ok.part holds21_35 0 1218 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_33 1931 2053) (Block.part data21_34 0 1491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 1931 2053 (by decide +kernel)) (Block.ok.part holds21_34 0 1491 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_32 2551 1433) (Block.part data21_33 0 1931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 2551 1433 (by decide +kernel)) (Block.ok.part holds21_33 0 1931 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_31 3007 977) (Block.part data21_32 0 2551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 3007 977 (by decide +kernel)) (Block.ok.part holds21_32 0 2551 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_30 3274 710) (Block.part data21_31 0 3007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 3274 710 (by decide +kernel)) (Block.ok.part holds21_31 0 3007 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_29 3373 612) (Block.part data21_30 0 3274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 3373 612 (by decide +kernel)) (Block.ok.part holds21_30 0 3274 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_28 3539 445) (Block.part data21_29 0 3373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 3539 445 (by decide +kernel)) (Block.ok.part holds21_29 0 3373 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_27 3740 244) (Block.part data21_28 0 3539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 3740 244 (by decide +kernel)) (Block.ok.part holds21_28 0 3539 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_26 3913 71) (Block.part data21_27 0 3740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 3913 71 (by decide +kernel)) (Block.ok.part holds21_27 0 3740 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.part data21_26 129 3784)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_26 129 3784 (by decide +kernel))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_25 399 3585) (Block.part data21_26 0 129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 399 3585 (by decide +kernel)) (Block.ok.part holds21_26 0 129 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_24 552 3432) (Block.part data21_25 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 552 3432 (by decide +kernel)) (Block.ok.part holds21_25 0 399 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_23 673 3311) (Block.part data21_24 0 552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 673 3311 (by decide +kernel)) (Block.ok.part holds21_24 0 552 (by decide +kernel)))
