module

public import PeakReview.Proofs.Edge16S069.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,890 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S069
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part data21_51 3393 608) (Block.part data21_52 0 3007))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 3393 608 (by decide +kernel)) (Block.ok.part holds21_52 0 3007 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_50 3765 236) (Block.part data21_51 0 3393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 3765 236 (by decide +kernel)) (Block.ok.part holds21_51 0 3393 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.part data21_50 161 3604)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_50 161 3604 (by decide +kernel))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_49 304 3696) (Block.part data21_50 0 161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 304 3696 (by decide +kernel)) (Block.ok.part holds21_50 0 161 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_48 386 3615) (Block.part data21_49 0 304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 386 3615 (by decide +kernel)) (Block.ok.part holds21_49 0 304 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_47 657 3343) (Block.part data21_48 0 386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 657 3343 (by decide +kernel)) (Block.ok.part holds21_48 0 386 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_46 952 3049) (Block.part data21_47 0 657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 952 3049 (by decide +kernel)) (Block.ok.part holds21_47 0 657 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_45 1116 2885) (Block.part data21_46 0 952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 1116 2885 (by decide +kernel)) (Block.ok.part holds21_46 0 952 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_44 1221 2779) (Block.part data21_45 0 1116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 1221 2779 (by decide +kernel)) (Block.ok.part holds21_45 0 1116 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_43 1480 2521) (Block.part data21_44 0 1221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 1480 2521 (by decide +kernel)) (Block.ok.part holds21_44 0 1221 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_42 1838 2163) (Block.part data21_43 0 1480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 1838 2163 (by decide +kernel)) (Block.ok.part holds21_43 0 1480 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_41 1980 2020) (Block.part data21_42 0 1838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 1980 2020 (by decide +kernel)) (Block.ok.part holds21_42 0 1838 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_40 1993 2008) (Block.part data21_41 0 1980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 1993 2008 (by decide +kernel)) (Block.ok.part holds21_41 0 1980 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_39 2022 1979) (Block.part data21_40 0 1993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 2022 1979 (by decide +kernel)) (Block.ok.part holds21_40 0 1993 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_38 2147 1853) (Block.part data21_39 0 2022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 2147 1853 (by decide +kernel)) (Block.ok.part holds21_39 0 2022 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_37 2209 1792) (Block.part data21_38 0 2147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 2209 1792 (by decide +kernel)) (Block.ok.part holds21_38 0 2147 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_36 2336 1664) (Block.part data21_37 0 2209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 2336 1664 (by decide +kernel)) (Block.ok.part holds21_37 0 2209 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_35 2767 1234) (Block.part data21_36 0 2336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 2767 1234 (by decide +kernel)) (Block.ok.part holds21_36 0 2336 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_34 3080 921) (Block.part data21_35 0 2767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 3080 921 (by decide +kernel)) (Block.ok.part holds21_35 0 2767 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_33 3349 651) (Block.part data21_34 0 3080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 3349 651 (by decide +kernel)) (Block.ok.part holds21_34 0 3080 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_32 3500 501) (Block.part data21_33 0 3349))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 3500 501 (by decide +kernel)) (Block.ok.part holds21_33 0 3349 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_31 3747 254) (Block.part data21_32 0 3500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 3747 254 (by decide +kernel)) (Block.ok.part holds21_32 0 3500 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_30 3883 117) (Block.part data21_31 0 3747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 3883 117 (by decide +kernel)) (Block.ok.part holds21_31 0 3747 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_29 3913 88) (Block.part data21_30 0 3883))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 3913 88 (by decide +kernel)) (Block.ok.part holds21_30 0 3883 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.part data21_29 223 3690)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_29 223 3690 (by decide +kernel))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_28 538 3463) (Block.part data21_29 0 223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 538 3463 (by decide +kernel)) (Block.ok.part holds21_29 0 223 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_27 955 3045) (Block.part data21_28 0 538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 955 3045 (by decide +kernel)) (Block.ok.part holds21_28 0 538 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_26 1297 2704) (Block.part data21_27 0 955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 1297 2704 (by decide +kernel)) (Block.ok.part holds21_27 0 955 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_25 1653 2348) (Block.part data21_26 0 1297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 1653 2348 (by decide +kernel)) (Block.ok.part holds21_26 0 1297 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_24 1999 2001) (Block.part data21_25 0 1653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 1999 2001 (by decide +kernel)) (Block.ok.part holds21_25 0 1653 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_23 2369 1632) (Block.part data21_24 0 1999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 2369 1632 (by decide +kernel)) (Block.ok.part holds21_24 0 1999 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_22 2816 1184) (Block.part data21_23 0 2369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 2816 1184 (by decide +kernel)) (Block.ok.part holds21_23 0 2369 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_21 3082 919) (Block.part data21_22 0 2816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 3082 919 (by decide +kernel)) (Block.ok.part holds21_22 0 2816 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_20 3275 726) (Block.part data21_21 0 3082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 3275 726 (by decide +kernel)) (Block.ok.part holds21_21 0 3082 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_19 3363 637) (Block.part data21_20 0 3275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 3363 637 (by decide +kernel)) (Block.ok.part holds21_20 0 3275 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_18 3531 470) (Block.part data21_19 0 3363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 3531 470 (by decide +kernel)) (Block.ok.part holds21_19 0 3363 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_17 3905 96) (Block.part data21_18 0 3531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3905 96 (by decide +kernel)) (Block.ok.part holds21_18 0 3531 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.part data21_17 267 3638)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_17 267 3638 (by decide +kernel))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_16 537 3463) (Block.part data21_17 0 267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 537 3463 (by decide +kernel)) (Block.ok.part holds21_17 0 267 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_15 1045 2956) (Block.part data21_16 0 537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1045 2956 (by decide +kernel)) (Block.ok.part holds21_16 0 537 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_14 1749 2252) (Block.part data21_15 0 1045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 1749 2252 (by decide +kernel)) (Block.ok.part holds21_15 0 1045 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_13 2675 1325) (Block.part data21_14 0 1749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2675 1325 (by decide +kernel)) (Block.ok.part holds21_14 0 1749 (by decide +kernel)))
