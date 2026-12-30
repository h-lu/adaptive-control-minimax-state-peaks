module

public import PeakReview.Proofs.Edge16S075.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,191 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part data23_29 1770 2253) (Block.part data23_30 0 1621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_29 1770 2253 (by decide +kernel)) (Block.ok.part holds23_30 0 1621 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part data23_28 1813 2210) (Block.part data23_29 0 1770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_28 1813 2210 (by decide +kernel)) (Block.ok.part holds23_29 0 1770 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_27 2039 1984) (Block.part data23_28 0 1813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 2039 1984 (by decide +kernel)) (Block.ok.part holds23_28 0 1813 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_26 2356 1667) (Block.part data23_27 0 2039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 2356 1667 (by decide +kernel)) (Block.ok.part holds23_27 0 2039 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_25 2766 1257) (Block.part data23_26 0 2356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 2766 1257 (by decide +kernel)) (Block.ok.part holds23_26 0 2356 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_24 3242 781) (Block.part data23_25 0 2766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 3242 781 (by decide +kernel)) (Block.ok.part holds23_25 0 2766 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_23 3633 390) (Block.part data23_24 0 3242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 3633 390 (by decide +kernel)) (Block.ok.part holds23_24 0 3242 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_22 3883 140) (Block.part data23_23 0 3633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 3883 140 (by decide +kernel)) (Block.ok.part holds23_23 0 3633 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.part data23_22 298 3585)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_22 298 3585 (by decide +kernel))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.add (Block.part data23_21 755 3268) (Block.part data23_22 0 298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 755 3268 (by decide +kernel)) (Block.ok.part holds23_22 0 298 (by decide +kernel)))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_20 1378 2645) (Block.part data23_21 0 755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 1378 2645 (by decide +kernel)) (Block.ok.part holds23_21 0 755 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_19 1944 2079) (Block.part data23_20 0 1378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 1944 2079 (by decide +kernel)) (Block.ok.part holds23_20 0 1378 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_18 2517 1507) (Block.part data23_19 0 1944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 2517 1507 (by decide +kernel)) (Block.ok.part holds23_19 0 1944 (by decide +kernel)))

theorem holds22_21 : Block.ok 16 data22_21 :=
  Block.pass (b := (Block.add (Block.part data23_17 3270 753) (Block.part data23_18 0 2517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_17 3270 753 (by decide +kernel)) (Block.ok.part holds23_18 0 2517 (by decide +kernel)))

theorem holds22_20 : Block.ok 16 data22_20 :=
  Block.pass (b := (Block.add (Block.part data23_16 4001 22) (Block.part data23_17 0 3270))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_16 4001 22 (by decide +kernel)) (Block.ok.part holds23_17 0 3270 (by decide +kernel)))

theorem holds22_19 : Block.ok 16 data22_19 :=
  Block.pass (b := (Block.part data23_16 617 3384)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_16 617 3384 (by decide +kernel))

theorem holds22_18 : Block.ok 16 data22_18 :=
  Block.pass (b := (Block.add (Block.part data23_15 1328 2695) (Block.part data23_16 0 617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_15 1328 2695 (by decide +kernel)) (Block.ok.part holds23_16 0 617 (by decide +kernel)))

theorem holds22_17 : Block.ok 16 data22_17 :=
  Block.pass (b := (Block.add (Block.part data23_14 2089 1934) (Block.part data23_15 0 1328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_14 2089 1934 (by decide +kernel)) (Block.ok.part holds23_15 0 1328 (by decide +kernel)))

theorem holds22_16 : Block.ok 16 data22_16 :=
  Block.pass (b := (Block.add (Block.part data23_13 2637 1386) (Block.part data23_14 0 2089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_13 2637 1386 (by decide +kernel)) (Block.ok.part holds23_14 0 2089 (by decide +kernel)))

theorem holds22_15 : Block.ok 16 data22_15 :=
  Block.pass (b := (Block.add (Block.part data23_12 3229 794) (Block.part data23_13 0 2637))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_12 3229 794 (by decide +kernel)) (Block.ok.part holds23_13 0 2637 (by decide +kernel)))

theorem holds22_14 : Block.ok 16 data22_14 :=
  Block.pass (b := (Block.part data23_12 43 3186)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_12 43 3186 (by decide +kernel))

theorem holds22_13 : Block.ok 16 data22_13 :=
  Block.pass (b := (Block.add (Block.part data23_11 980 3043) (Block.part data23_12 0 43))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_11 980 3043 (by decide +kernel)) (Block.ok.part holds23_12 0 43 (by decide +kernel)))

theorem holds22_12 : Block.ok 16 data22_12 :=
  Block.pass (b := (Block.add (Block.part data23_10 1612 2411) (Block.part data23_11 0 980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_10 1612 2411 (by decide +kernel)) (Block.ok.part holds23_11 0 980 (by decide +kernel)))

theorem holds22_11 : Block.ok 16 data22_11 :=
  Block.pass (b := (Block.add (Block.part data23_9 1948 2075) (Block.part data23_10 0 1612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_9 1948 2075 (by decide +kernel)) (Block.ok.part holds23_10 0 1612 (by decide +kernel)))

theorem holds22_10 : Block.ok 16 data22_10 :=
  Block.pass (b := (Block.add (Block.part data23_8 2196 1827) (Block.part data23_9 0 1948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_8 2196 1827 (by decide +kernel)) (Block.ok.part holds23_9 0 1948 (by decide +kernel)))

theorem holds22_9 : Block.ok 16 data22_9 :=
  Block.pass (b := (Block.add (Block.part data23_7 2257 1766) (Block.part data23_8 0 2196))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_7 2257 1766 (by decide +kernel)) (Block.ok.part holds23_8 0 2196 (by decide +kernel)))

theorem holds22_8 : Block.ok 16 data22_8 :=
  Block.pass (b := (Block.add (Block.part data23_6 2425 1598) (Block.part data23_7 0 2257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_6 2425 1598 (by decide +kernel)) (Block.ok.part holds23_7 0 2257 (by decide +kernel)))

theorem holds22_7 : Block.ok 16 data22_7 :=
  Block.pass (b := (Block.add (Block.part data23_5 2930 1093) (Block.part data23_6 0 2425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_5 2930 1093 (by decide +kernel)) (Block.ok.part holds23_6 0 2425 (by decide +kernel)))

theorem holds22_6 : Block.ok 16 data22_6 :=
  Block.pass (b := (Block.add (Block.part data23_4 3706 317) (Block.part data23_5 0 2930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_4 3706 317 (by decide +kernel)) (Block.ok.part holds23_5 0 2930 (by decide +kernel)))

theorem holds22_5 : Block.ok 16 data22_5 :=
  Block.pass (b := (Block.part data23_4 342 3364)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_4 342 3364 (by decide +kernel))

theorem holds22_4 : Block.ok 16 data22_4 :=
  Block.pass (b := (Block.add (Block.part data23_3 890 3133) (Block.part data23_4 0 342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_3 890 3133 (by decide +kernel)) (Block.ok.part holds23_4 0 342 (by decide +kernel)))

theorem holds22_3 : Block.ok 16 data22_3 :=
  Block.pass (b := (Block.add (Block.part data23_2 1619 2404) (Block.part data23_3 0 890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_2 1619 2404 (by decide +kernel)) (Block.ok.part holds23_3 0 890 (by decide +kernel)))

theorem holds22_2 : Block.ok 16 data22_2 :=
  Block.pass (b := (Block.add (Block.part data23_1 2227 1796) (Block.part data23_2 0 1619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_1 2227 1796 (by decide +kernel)) (Block.ok.part holds23_2 0 1619 (by decide +kernel)))

theorem holds22_1 : Block.ok 16 data22_1 :=
  Block.pass (b := (Block.add (Block.part data23_0 3114 909) (Block.part data23_1 0 2227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_0 3114 909 (by decide +kernel)) (Block.ok.part holds23_1 0 2227 (by decide +kernel)))

theorem holds22_0 : Block.ok 16 data22_0 :=
  Block.pass (b := (Block.part data23_0 0 3114)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_0 0 3114 (by decide +kernel))

theorem holds21_65 : Block.ok 16 data21_65 :=
  Block.pass (b := (Block.add (Block.part data22_60 3621 356) data22_61)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_60 3621 356 (by decide +kernel)) holds22_61)

theorem holds21_64 : Block.ok 16 data21_64 :=
  Block.pass (b := (Block.add (Block.part data22_59 3329 649) (Block.part data22_60 0 3621))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_59 3329 649 (by decide +kernel)) (Block.ok.part holds22_60 0 3621 (by decide +kernel)))

theorem holds21_63 : Block.ok 16 data21_63 :=
  Block.pass (b := (Block.add (Block.part data22_58 3126 851) (Block.part data22_59 0 3329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_58 3126 851 (by decide +kernel)) (Block.ok.part holds22_59 0 3329 (by decide +kernel)))

theorem holds21_62 : Block.ok 16 data21_62 :=
  Block.pass (b := (Block.add (Block.part data22_57 2995 983) (Block.part data22_58 0 3126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_57 2995 983 (by decide +kernel)) (Block.ok.part holds22_58 0 3126 (by decide +kernel)))

theorem holds21_61 : Block.ok 16 data21_61 :=
  Block.pass (b := (Block.add (Block.part data22_56 2967 1010) (Block.part data22_57 0 2995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_56 2967 1010 (by decide +kernel)) (Block.ok.part holds22_57 0 2995 (by decide +kernel)))

theorem holds21_60 : Block.ok 16 data21_60 :=
  Block.pass (b := (Block.add (Block.part data22_55 2955 1023) (Block.part data22_56 0 2967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_55 2955 1023 (by decide +kernel)) (Block.ok.part holds22_56 0 2967 (by decide +kernel)))

theorem holds21_59 : Block.ok 16 data21_59 :=
  Block.pass (b := (Block.add (Block.part data22_54 3099 878) (Block.part data22_55 0 2955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_54 3099 878 (by decide +kernel)) (Block.ok.part holds22_55 0 2955 (by decide +kernel)))
