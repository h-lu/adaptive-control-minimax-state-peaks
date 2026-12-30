module

public import PeakReview.Proofs.Edge16S026.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,731 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S026
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_23 1293 2688) (Block.part data22_24 0 1332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 1293 2688 (by decide +kernel)) (Block.ok.part holds22_24 0 1332 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_22 1660 2321) (Block.part data22_23 0 1293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 1660 2321 (by decide +kernel)) (Block.ok.part holds22_23 0 1293 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_21 2065 1916) (Block.part data22_22 0 1660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 2065 1916 (by decide +kernel)) (Block.ok.part holds22_22 0 1660 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_20 2312 1669) (Block.part data22_21 0 2065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 2312 1669 (by decide +kernel)) (Block.ok.part holds22_21 0 2065 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_19 2607 1375) (Block.part data22_20 0 2312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 2607 1375 (by decide +kernel)) (Block.ok.part holds22_20 0 2312 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_18 2835 1146) (Block.part data22_19 0 2607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 2835 1146 (by decide +kernel)) (Block.ok.part holds22_19 0 2607 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.add (Block.part data22_17 3152 829) (Block.part data22_18 0 2835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 3152 829 (by decide +kernel)) (Block.ok.part holds22_18 0 2835 (by decide +kernel)))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_16 3488 493) (Block.part data22_17 0 3152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 3488 493 (by decide +kernel)) (Block.ok.part holds22_17 0 3152 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_15 3833 148) (Block.part data22_16 0 3488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 3833 148 (by decide +kernel)) (Block.ok.part holds22_16 0 3488 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.part data22_15 531 3302)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_15 531 3302 (by decide +kernel))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_14 1250 2732) (Block.part data22_15 0 531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 1250 2732 (by decide +kernel)) (Block.ok.part holds22_15 0 531 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_13 1872 2109) (Block.part data22_14 0 1250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 1872 2109 (by decide +kernel)) (Block.ok.part holds22_14 0 1250 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_12 2568 1413) (Block.part data22_13 0 1872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 2568 1413 (by decide +kernel)) (Block.ok.part holds22_13 0 1872 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_11 3204 777) (Block.part data22_12 0 2568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3204 777 (by decide +kernel)) (Block.ok.part holds22_12 0 2568 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 3862 119) (Block.part data22_11 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 3862 119 (by decide +kernel)) (Block.ok.part holds22_11 0 3204 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.part data22_10 517 3345)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_10 517 3345 (by decide +kernel))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_9 1157 2825) (Block.part data22_10 0 517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1157 2825 (by decide +kernel)) (Block.ok.part holds22_10 0 517 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_8 1794 2187) (Block.part data22_9 0 1157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1794 2187 (by decide +kernel)) (Block.ok.part holds22_9 0 1157 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 2382 1599) (Block.part data22_8 0 1794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2382 1599 (by decide +kernel)) (Block.ok.part holds22_8 0 1794 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 2999 982) (Block.part data22_7 0 2382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2999 982 (by decide +kernel)) (Block.ok.part holds22_7 0 2382 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 3731 250) (Block.part data22_6 0 2999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 3731 250 (by decide +kernel)) (Block.ok.part holds22_6 0 2999 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.part data22_5 556 3175)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 556 3175 (by decide +kernel))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 1280 2702) (Block.part data22_5 0 556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 1280 2702 (by decide +kernel)) (Block.ok.part holds22_5 0 556 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 1787 2194) (Block.part data22_4 0 1280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1787 2194 (by decide +kernel)) (Block.ok.part holds22_4 0 1280 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2345 1636) (Block.part data22_3 0 1787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2345 1636 (by decide +kernel)) (Block.ok.part holds22_3 0 1787 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2967 1014) (Block.part data22_2 0 2345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2967 1014 (by decide +kernel)) (Block.ok.part holds22_2 0 2345 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3507 474) (Block.part data22_1 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3507 474 (by decide +kernel)) (Block.ok.part holds22_1 0 2967 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3507)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3507 (by decide +kernel))

theorem holds20_69 : Block.ok 16 data20_69 :=
  Block.pass (b := (Block.part data21_64 771 3232)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_64 771 3232 (by decide +kernel))

theorem holds20_68 : Block.ok 16 data20_68 :=
  Block.pass (b := (Block.add (Block.part data21_63 1419 2583) (Block.part data21_64 0 771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_63 1419 2583 (by decide +kernel)) (Block.ok.part holds21_64 0 771 (by decide +kernel)))

theorem holds20_67 : Block.ok 16 data20_67 :=
  Block.pass (b := (Block.add (Block.part data21_62 1847 2156) (Block.part data21_63 0 1419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_62 1847 2156 (by decide +kernel)) (Block.ok.part holds21_63 0 1419 (by decide +kernel)))

theorem holds20_66 : Block.ok 16 data20_66 :=
  Block.pass (b := (Block.add (Block.part data21_61 2277 1725) (Block.part data21_62 0 1847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_61 2277 1725 (by decide +kernel)) (Block.ok.part holds21_62 0 1847 (by decide +kernel)))

theorem holds20_65 : Block.ok 16 data20_65 :=
  Block.pass (b := (Block.add (Block.part data21_60 2499 1503) (Block.part data21_61 0 2277))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_60 2499 1503 (by decide +kernel)) (Block.ok.part holds21_61 0 2277 (by decide +kernel)))

theorem holds20_64 : Block.ok 16 data20_64 :=
  Block.pass (b := (Block.add (Block.part data21_59 2801 1202) (Block.part data21_60 0 2499))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_59 2801 1202 (by decide +kernel)) (Block.ok.part holds21_60 0 2499 (by decide +kernel)))

theorem holds20_63 : Block.ok 16 data20_63 :=
  Block.pass (b := (Block.add (Block.part data21_58 3219 783) (Block.part data21_59 0 2801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_58 3219 783 (by decide +kernel)) (Block.ok.part holds21_59 0 2801 (by decide +kernel)))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.add (Block.part data21_57 3608 394) (Block.part data21_58 0 3219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_57 3608 394 (by decide +kernel)) (Block.ok.part holds21_58 0 3219 (by decide +kernel)))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.add (Block.part data21_56 3901 102) (Block.part data21_57 0 3608))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 3901 102 (by decide +kernel)) (Block.ok.part holds21_57 0 3608 (by decide +kernel)))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.part data21_56 91 3810)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_56 91 3810 (by decide +kernel))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part data21_55 383 3619) (Block.part data21_56 0 91))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 383 3619 (by decide +kernel)) (Block.ok.part holds21_56 0 91 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_54 625 3377) (Block.part data21_55 0 383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 625 3377 (by decide +kernel)) (Block.ok.part holds21_55 0 383 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_53 940 3063) (Block.part data21_54 0 625))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 940 3063 (by decide +kernel)) (Block.ok.part holds21_54 0 625 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_52 1187 2815) (Block.part data21_53 0 940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 1187 2815 (by decide +kernel)) (Block.ok.part holds21_53 0 940 (by decide +kernel)))
