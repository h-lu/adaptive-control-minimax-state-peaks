module

public import PeakReview.Proofs.Edge16S037.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,480 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S037
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 2143 1834) (Block.part data23_4 0 1851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 2143 1834 (by decide +kernel)) (Block.ok.part holds23_4 0 1851 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 2414 1563) (Block.part data23_3 0 2143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 2414 1563 (by decide +kernel)) (Block.ok.part holds23_3 0 2143 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2826 1151) (Block.part data23_2 0 2414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2826 1151 (by decide +kernel)) (Block.ok.part holds23_2 0 2414 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3382 595) (Block.part data23_1 0 2826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3382 595 (by decide +kernel)) (Block.ok.part holds23_1 0 2826 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3382)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3382 (by decide +kernel))

theorem holds21_30 : Block.ok 16 data21_30 :=
  Block.pass (b := (Block.part data22_28 593 3355)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_28 593 3355 (by decide +kernel))

theorem holds21_29 : Block.ok 16 data21_29 :=
  Block.pass (b := (Block.add (Block.part data22_27 986 2962) (Block.part data22_28 0 593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_27 986 2962 (by decide +kernel)) (Block.ok.part holds22_28 0 593 (by decide +kernel)))

theorem holds21_28 : Block.ok 16 data21_28 :=
  Block.pass (b := (Block.add (Block.part data22_26 1399 2548) (Block.part data22_27 0 986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_26 1399 2548 (by decide +kernel)) (Block.ok.part holds22_27 0 986 (by decide +kernel)))

theorem holds21_27 : Block.ok 16 data21_27 :=
  Block.pass (b := (Block.add (Block.part data22_25 1577 2371) (Block.part data22_26 0 1399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_25 1577 2371 (by decide +kernel)) (Block.ok.part holds22_26 0 1399 (by decide +kernel)))

theorem holds21_26 : Block.ok 16 data21_26 :=
  Block.pass (b := (Block.add (Block.part data22_24 1945 2002) (Block.part data22_25 0 1577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_24 1945 2002 (by decide +kernel)) (Block.ok.part holds22_25 0 1577 (by decide +kernel)))

theorem holds21_25 : Block.ok 16 data21_25 :=
  Block.pass (b := (Block.add (Block.part data22_23 2418 1530) (Block.part data22_24 0 1945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_23 2418 1530 (by decide +kernel)) (Block.ok.part holds22_24 0 1945 (by decide +kernel)))

theorem holds21_24 : Block.ok 16 data21_24 :=
  Block.pass (b := (Block.add (Block.part data22_22 2861 1086) (Block.part data22_23 0 2418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_22 2861 1086 (by decide +kernel)) (Block.ok.part holds22_23 0 2418 (by decide +kernel)))

theorem holds21_23 : Block.ok 16 data21_23 :=
  Block.pass (b := (Block.add (Block.part data22_21 3267 681) (Block.part data22_22 0 2861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_21 3267 681 (by decide +kernel)) (Block.ok.part holds22_22 0 2861 (by decide +kernel)))

theorem holds21_22 : Block.ok 16 data21_22 :=
  Block.pass (b := (Block.add (Block.part data22_20 3691 256) (Block.part data22_21 0 3267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_20 3691 256 (by decide +kernel)) (Block.ok.part holds22_21 0 3267 (by decide +kernel)))

theorem holds21_21 : Block.ok 16 data21_21 :=
  Block.pass (b := (Block.part data22_20 298 3393)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_20 298 3393 (by decide +kernel))

theorem holds21_20 : Block.ok 16 data21_20 :=
  Block.pass (b := (Block.add (Block.part data22_19 713 3235) (Block.part data22_20 0 298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_19 713 3235 (by decide +kernel)) (Block.ok.part holds22_20 0 298 (by decide +kernel)))

theorem holds21_19 : Block.ok 16 data21_19 :=
  Block.pass (b := (Block.add (Block.part data22_18 1035 2912) (Block.part data22_19 0 713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_18 1035 2912 (by decide +kernel)) (Block.ok.part holds22_19 0 713 (by decide +kernel)))

theorem holds21_18 : Block.ok 16 data21_18 :=
  Block.pass (b := (Block.add (Block.part data22_17 1182 2766) (Block.part data22_18 0 1035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_17 1182 2766 (by decide +kernel)) (Block.ok.part holds22_18 0 1035 (by decide +kernel)))

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_16 1161 2786) (Block.part data22_17 0 1182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_16 1161 2786 (by decide +kernel)) (Block.ok.part holds22_17 0 1182 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_15 1099 2849) (Block.part data22_16 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_15 1099 2849 (by decide +kernel)) (Block.ok.part holds22_16 0 1161 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_14 935 3012) (Block.part data22_15 0 1099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_14 935 3012 (by decide +kernel)) (Block.ok.part holds22_15 0 1099 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_13 966 2982) (Block.part data22_14 0 935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_13 966 2982 (by decide +kernel)) (Block.ok.part holds22_14 0 935 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_12 1134 2813) (Block.part data22_13 0 966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 1134 2813 (by decide +kernel)) (Block.ok.part holds22_13 0 966 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_11 1305 2643) (Block.part data22_12 0 1134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1305 2643 (by decide +kernel)) (Block.ok.part holds22_12 0 1134 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_10 1466 2481) (Block.part data22_11 0 1305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1466 2481 (by decide +kernel)) (Block.ok.part holds22_11 0 1305 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_9 1627 2321) (Block.part data22_10 0 1466))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1627 2321 (by decide +kernel)) (Block.ok.part holds22_10 0 1466 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_8 1850 2097) (Block.part data22_9 0 1627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1850 2097 (by decide +kernel)) (Block.ok.part holds22_9 0 1627 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_7 2101 1847) (Block.part data22_8 0 1850))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2101 1847 (by decide +kernel)) (Block.ok.part holds22_8 0 1850 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_6 2299 1648) (Block.part data22_7 0 2101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 2299 1648 (by decide +kernel)) (Block.ok.part holds22_7 0 2101 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_5 2341 1607) (Block.part data22_6 0 2299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2341 1607 (by decide +kernel)) (Block.ok.part holds22_6 0 2299 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 2514 1433) (Block.part data22_5 0 2341))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2514 1433 (by decide +kernel)) (Block.ok.part holds22_5 0 2341 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2648 1300) (Block.part data22_4 0 2514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2648 1300 (by decide +kernel)) (Block.ok.part holds22_4 0 2514 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2749 1198) (Block.part data22_3 0 2648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2749 1198 (by decide +kernel)) (Block.ok.part holds22_3 0 2648 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2925 1023) (Block.part data22_2 0 2749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2925 1023 (by decide +kernel)) (Block.ok.part holds22_2 0 2749 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3296 651) (Block.part data22_1 0 2925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3296 651 (by decide +kernel)) (Block.ok.part holds22_1 0 2925 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3296)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3296 (by decide +kernel))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.part data21_30 674 3314)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_30 674 3314 (by decide +kernel))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_29 1227 2761) (Block.part data21_30 0 674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 1227 2761 (by decide +kernel)) (Block.ok.part holds21_30 0 674 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_28 1856 2131) (Block.part data21_29 0 1227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 1856 2131 (by decide +kernel)) (Block.ok.part holds21_29 0 1227 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_27 2333 1655) (Block.part data21_28 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 2333 1655 (by decide +kernel)) (Block.ok.part holds21_28 0 1856 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_26 2814 1173) (Block.part data21_27 0 2333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 2814 1173 (by decide +kernel)) (Block.ok.part holds21_27 0 2333 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_25 3112 876) (Block.part data21_26 0 2814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 3112 876 (by decide +kernel)) (Block.ok.part holds21_26 0 2814 (by decide +kernel)))
