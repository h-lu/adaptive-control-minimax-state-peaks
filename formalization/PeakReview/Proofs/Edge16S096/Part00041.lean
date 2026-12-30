module

public import PeakReview.Proofs.Edge16S096.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,014 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S096
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_21 1747 2276) (Block.part data21_22 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 1747 2276 (by decide +kernel)) (Block.ok.part holds21_22 0 1641 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_20 1878 2145) (Block.part data21_21 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 1878 2145 (by decide +kernel)) (Block.ok.part holds21_21 0 1747 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_19 2269 1754) (Block.part data21_20 0 1878))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2269 1754 (by decide +kernel)) (Block.ok.part holds21_20 0 1878 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_18 2634 1389) (Block.part data21_19 0 2269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 2634 1389 (by decide +kernel)) (Block.ok.part holds21_19 0 2269 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_17 3113 910) (Block.part data21_18 0 2634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3113 910 (by decide +kernel)) (Block.ok.part holds21_18 0 2634 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_16 3424 599) (Block.part data21_17 0 3113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 3424 599 (by decide +kernel)) (Block.ok.part holds21_17 0 3113 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_15 3764 259) (Block.part data21_16 0 3424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 3764 259 (by decide +kernel)) (Block.ok.part holds21_16 0 3424 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.part data21_15 166 3598)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_15 166 3598 (by decide +kernel))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_14 633 3389) (Block.part data21_15 0 166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 633 3389 (by decide +kernel)) (Block.ok.part holds21_15 0 166 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_13 1040 2983) (Block.part data21_14 0 633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 1040 2983 (by decide +kernel)) (Block.ok.part holds21_14 0 633 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_12 1384 2639) (Block.part data21_13 0 1040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1384 2639 (by decide +kernel)) (Block.ok.part holds21_13 0 1040 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_11 1817 2206) (Block.part data21_12 0 1384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1817 2206 (by decide +kernel)) (Block.ok.part holds21_12 0 1384 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_10 2257 1766) (Block.part data21_11 0 1817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2257 1766 (by decide +kernel)) (Block.ok.part holds21_11 0 1817 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_9 2703 1320) (Block.part data21_10 0 2257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 2703 1320 (by decide +kernel)) (Block.ok.part holds21_10 0 2257 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_8 3046 977) (Block.part data21_9 0 2703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 3046 977 (by decide +kernel)) (Block.ok.part holds21_9 0 2703 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 3361 661) (Block.part data21_8 0 3046))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3361 661 (by decide +kernel)) (Block.ok.part holds21_8 0 3046 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 3678 345) (Block.part data21_7 0 3361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 3678 345 (by decide +kernel)) (Block.ok.part holds21_7 0 3361 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 3996 27) (Block.part data21_6 0 3678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3996 27 (by decide +kernel)) (Block.ok.part holds21_6 0 3678 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.part data21_5 490 3506)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 490 3506 (by decide +kernel))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 1011 3012) (Block.part data21_5 0 490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1011 3012 (by decide +kernel)) (Block.ok.part holds21_5 0 490 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 1545 2478) (Block.part data21_4 0 1011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1545 2478 (by decide +kernel)) (Block.ok.part holds21_4 0 1011 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1974 2049) (Block.part data21_3 0 1545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1974 2049 (by decide +kernel)) (Block.ok.part holds21_3 0 1545 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2475 1548) (Block.part data21_2 0 1974))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2475 1548 (by decide +kernel)) (Block.ok.part holds21_2 0 1974 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3198 824) (Block.part data21_1 0 2475))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3198 824 (by decide +kernel)) (Block.ok.part holds21_1 0 2475 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3198)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3198 (by decide +kernel))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.part data20_60 90 3902)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_60 90 3902 (by decide +kernel))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_58 3931 60) (Block.add data20_59 (Block.part data20_60 0 90)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 3931 60 (by decide +kernel)) (Block.ok.add holds20_59 (Block.ok.part holds20_60 0 90 (by decide +kernel))))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_57 3739 252) (Block.part data20_58 0 3931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 3739 252 (by decide +kernel)) (Block.ok.part holds20_58 0 3931 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_56 3395 596) (Block.part data20_57 0 3739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 3395 596 (by decide +kernel)) (Block.ok.part holds20_57 0 3739 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_55 3009 982) (Block.part data20_56 0 3395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 3009 982 (by decide +kernel)) (Block.ok.part holds20_56 0 3395 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_54 2667 1324) (Block.part data20_55 0 3009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 2667 1324 (by decide +kernel)) (Block.ok.part holds20_55 0 3009 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_53 2322 1669) (Block.part data20_54 0 2667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 2322 1669 (by decide +kernel)) (Block.ok.part holds20_54 0 2667 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_52 2127 1864) (Block.part data20_53 0 2322))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 2127 1864 (by decide +kernel)) (Block.ok.part holds20_53 0 2322 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_51 2007 1984) (Block.part data20_52 0 2127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 2007 1984 (by decide +kernel)) (Block.ok.part holds20_52 0 2127 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_50 1686 2305) (Block.part data20_51 0 2007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 1686 2305 (by decide +kernel)) (Block.ok.part holds20_51 0 2007 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_49 1208 2783) (Block.part data20_50 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 1208 2783 (by decide +kernel)) (Block.ok.part holds20_50 0 1686 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_48 791 3201) (Block.part data20_49 0 1208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 791 3201 (by decide +kernel)) (Block.ok.part holds20_49 0 1208 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_47 297 3694) (Block.part data20_48 0 791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 297 3694 (by decide +kernel)) (Block.ok.part holds20_48 0 791 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_45 3752 239) (Block.add data20_46 (Block.part data20_47 0 297)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 3752 239 (by decide +kernel)) (Block.ok.add holds20_46 (Block.ok.part holds20_47 0 297 (by decide +kernel))))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_44 3444 547) (Block.part data20_45 0 3752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 3444 547 (by decide +kernel)) (Block.ok.part holds20_45 0 3752 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_43 3072 919) (Block.part data20_44 0 3444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 3072 919 (by decide +kernel)) (Block.ok.part holds20_44 0 3444 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_42 2764 1227) (Block.part data20_43 0 3072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 2764 1227 (by decide +kernel)) (Block.ok.part holds20_43 0 3072 (by decide +kernel)))
