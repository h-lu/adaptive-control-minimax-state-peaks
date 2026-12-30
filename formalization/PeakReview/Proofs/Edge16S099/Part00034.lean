module

public import PeakReview.Proofs.Edge16S099.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,266 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_17 1780 2237) (Block.part data26_18 0 1457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 1780 2237 (by decide +kernel)) (Block.ok.part holds26_18 0 1457 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_16 2114 1902) (Block.part data26_17 0 1780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 2114 1902 (by decide +kernel)) (Block.ok.part holds26_17 0 1780 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_15 2509 1507) (Block.part data26_16 0 2114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 2509 1507 (by decide +kernel)) (Block.ok.part holds26_16 0 2114 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_14 3021 995) (Block.part data26_15 0 2509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 3021 995 (by decide +kernel)) (Block.ok.part holds26_15 0 2509 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_13 3490 527) (Block.part data26_14 0 3021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 3490 527 (by decide +kernel)) (Block.ok.part holds26_14 0 3021 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_12 3865 151) (Block.part data26_13 0 3490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 3865 151 (by decide +kernel)) (Block.ok.part holds26_13 0 3490 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.part data26_12 77 3788)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_12 77 3788 (by decide +kernel))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_11 41 3975) (Block.part data26_12 0 77))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 41 3975 (by decide +kernel)) (Block.ok.part holds26_12 0 77 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_9 4003 13) (Block.add data26_10 (Block.part data26_11 0 41)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 4003 13 (by decide +kernel)) (Block.ok.add holds26_10 (Block.ok.part holds26_11 0 41 (by decide +kernel))))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_8 3997 19) (Block.part data26_9 0 4003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 3997 19 (by decide +kernel)) (Block.ok.part holds26_9 0 4003 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.part data26_8 24 3973)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_8 24 3973 (by decide +kernel))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_7 78 3938) (Block.part data26_8 0 24))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 78 3938 (by decide +kernel)) (Block.ok.part holds26_8 0 24 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_6 269 3748) (Block.part data26_7 0 78))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 269 3748 (by decide +kernel)) (Block.ok.part holds26_7 0 78 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_5 430 3586) (Block.part data26_6 0 269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 430 3586 (by decide +kernel)) (Block.ok.part holds26_6 0 269 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_4 698 3318) (Block.part data26_5 0 430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 698 3318 (by decide +kernel)) (Block.ok.part holds26_5 0 430 (by decide +kernel)))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_3 1036 2981) (Block.part data26_4 0 698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 1036 2981 (by decide +kernel)) (Block.ok.part holds26_4 0 698 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_2 1598 2418) (Block.part data26_3 0 1036))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 1598 2418 (by decide +kernel)) (Block.ok.part holds26_3 0 1036 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_1 2167 1849) (Block.part data26_2 0 1598))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 2167 1849 (by decide +kernel)) (Block.ok.part holds26_2 0 1598 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_0 3019 997) (Block.part data26_1 0 2167))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_0 3019 997 (by decide +kernel)) (Block.ok.part holds26_1 0 2167 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.part data26_0 0 3019)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_0 0 3019 (by decide +kernel))

theorem holds24_38 : Block.ok 16 data24_38 :=
  Block.pass (b := (Block.add (Block.part data25_43 2853 1099) data25_44)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_43 2853 1099 (by decide +kernel)) holds25_44)

theorem holds24_37 : Block.ok 16 data24_37 :=
  Block.pass (b := (Block.add (Block.part data25_42 1771 2180) (Block.part data25_43 0 2853))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_42 1771 2180 (by decide +kernel)) (Block.ok.part holds25_43 0 2853 (by decide +kernel)))

theorem holds24_36 : Block.ok 16 data24_36 :=
  Block.pass (b := (Block.add (Block.part data25_41 719 3233) (Block.part data25_42 0 1771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_41 719 3233 (by decide +kernel)) (Block.ok.part holds25_42 0 1771 (by decide +kernel)))

theorem holds24_35 : Block.ok 16 data24_35 :=
  Block.pass (b := (Block.add (Block.part data25_39 3671 280) (Block.add data25_40 (Block.part data25_41 0 719)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_39 3671 280 (by decide +kernel)) (Block.ok.add holds25_40 (Block.ok.part holds25_41 0 719 (by decide +kernel))))

theorem holds24_34 : Block.ok 16 data24_34 :=
  Block.pass (b := (Block.add (Block.part data25_38 2472 1480) (Block.part data25_39 0 3671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_38 2472 1480 (by decide +kernel)) (Block.ok.part holds25_39 0 3671 (by decide +kernel)))

theorem holds24_33 : Block.ok 16 data24_33 :=
  Block.pass (b := (Block.add (Block.part data25_37 1447 2505) (Block.part data25_38 0 2472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_37 1447 2505 (by decide +kernel)) (Block.ok.part holds25_38 0 2472 (by decide +kernel)))

theorem holds24_32 : Block.ok 16 data24_32 :=
  Block.pass (b := (Block.add (Block.part data25_36 464 3487) (Block.part data25_37 0 1447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_36 464 3487 (by decide +kernel)) (Block.ok.part holds25_37 0 1447 (by decide +kernel)))

theorem holds24_31 : Block.ok 16 data24_31 :=
  Block.pass (b := (Block.add (Block.part data25_34 3364 588) (Block.add data25_35 (Block.part data25_36 0 464)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_34 3364 588 (by decide +kernel)) (Block.ok.add holds25_35 (Block.ok.part holds25_36 0 464 (by decide +kernel))))

theorem holds24_30 : Block.ok 16 data24_30 :=
  Block.pass (b := (Block.add (Block.part data25_33 2415 1536) (Block.part data25_34 0 3364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_33 2415 1536 (by decide +kernel)) (Block.ok.part holds25_34 0 3364 (by decide +kernel)))

theorem holds24_29 : Block.ok 16 data24_29 :=
  Block.pass (b := (Block.add (Block.part data25_32 1576 2376) (Block.part data25_33 0 2415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 1576 2376 (by decide +kernel)) (Block.ok.part holds25_33 0 2415 (by decide +kernel)))

theorem holds24_28 : Block.ok 16 data24_28 :=
  Block.pass (b := (Block.add (Block.part data25_31 717 3235) (Block.part data25_32 0 1576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 717 3235 (by decide +kernel)) (Block.ok.part holds25_32 0 1576 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_29 3774 178) (Block.add data25_30 (Block.part data25_31 0 717)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 3774 178 (by decide +kernel)) (Block.ok.add holds25_30 (Block.ok.part holds25_31 0 717 (by decide +kernel))))

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_28 2823 1128) (Block.part data25_29 0 3774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 2823 1128 (by decide +kernel)) (Block.ok.part holds25_29 0 3774 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_27 1977 1975) (Block.part data25_28 0 2823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 1977 1975 (by decide +kernel)) (Block.ok.part holds25_28 0 2823 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_26 1060 2892) (Block.part data25_27 0 1977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 1060 2892 (by decide +kernel)) (Block.ok.part holds25_27 0 1977 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_25 187 3764) (Block.part data25_26 0 1060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 187 3764 (by decide +kernel)) (Block.ok.part holds25_26 0 1060 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_23 3388 564) (Block.add data25_24 (Block.part data25_25 0 187)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 3388 564 (by decide +kernel)) (Block.ok.add holds25_24 (Block.ok.part holds25_25 0 187 (by decide +kernel))))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_22 2676 1275) (Block.part data25_23 0 3388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 2676 1275 (by decide +kernel)) (Block.ok.part holds25_23 0 3388 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_21 2042 1910) (Block.part data25_22 0 2676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 2042 1910 (by decide +kernel)) (Block.ok.part holds25_22 0 2676 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_20 1470 2482) (Block.part data25_21 0 2042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 1470 2482 (by decide +kernel)) (Block.ok.part holds25_21 0 2042 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_19 992 2959) (Block.part data25_20 0 1470))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 992 2959 (by decide +kernel)) (Block.ok.part holds25_20 0 1470 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_18 571 3381) (Block.part data25_19 0 992))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 571 3381 (by decide +kernel)) (Block.ok.part holds25_19 0 992 (by decide +kernel)))
