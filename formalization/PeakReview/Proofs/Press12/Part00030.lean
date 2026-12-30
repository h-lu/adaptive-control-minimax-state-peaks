module

public import PeakReview.Proofs.Press12.Part00024

/-! Terminal root 12. The kernel checks every transition on 145,889 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds40_54 : Block.ok 12 data40_54 :=
  Block.pass (b := (Block.part data41_35 616 2969)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_35 616 2969 (by decide +kernel))

theorem holds40_53 : Block.ok 12 data40_53 :=
  Block.pass (b := (Block.add (Block.part data41_34 1857 2214) (Block.part data41_35 0 616))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_34 1857 2214 (by decide +kernel)) (Block.ok.part holds41_35 0 616 (by decide +kernel)))

theorem holds40_52 : Block.ok 12 data40_52 :=
  Block.pass (b := (Block.add (Block.part data41_33 2983 1089) (Block.part data41_34 0 1857))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_33 2983 1089 (by decide +kernel)) (Block.ok.part holds41_34 0 1857 (by decide +kernel)))

theorem holds40_51 : Block.ok 12 data40_51 :=
  Block.pass (b := (Block.add (Block.part data41_32 4070 1) (Block.part data41_33 0 2983))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_32 4070 1 (by decide +kernel)) (Block.ok.part holds41_33 0 2983 (by decide +kernel)))

theorem holds40_50 : Block.ok 12 data40_50 :=
  Block.pass (b := (Block.part data41_32 1031 3039)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_32 1031 3039 (by decide +kernel))

theorem holds40_49 : Block.ok 12 data40_49 :=
  Block.pass (b := (Block.add (Block.part data41_31 2415 1656) (Block.part data41_32 0 1031))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_31 2415 1656 (by decide +kernel)) (Block.ok.part holds41_32 0 1031 (by decide +kernel)))

theorem holds40_48 : Block.ok 12 data40_48 :=
  Block.pass (b := (Block.add (Block.part data41_30 3856 215) (Block.part data41_31 0 2415))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_30 3856 215 (by decide +kernel)) (Block.ok.part holds41_31 0 2415 (by decide +kernel)))

theorem holds40_47 : Block.ok 12 data40_47 :=
  Block.pass (b := (Block.part data41_30 867 2989)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_30 867 2989 (by decide +kernel))

theorem holds40_46 : Block.ok 12 data40_46 :=
  Block.pass (b := (Block.add (Block.part data41_29 2080 1991) (Block.part data41_30 0 867))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_29 2080 1991 (by decide +kernel)) (Block.ok.part holds41_30 0 867 (by decide +kernel)))

theorem holds40_45 : Block.ok 12 data40_45 :=
  Block.pass (b := (Block.add (Block.part data41_28 3463 608) (Block.part data41_29 0 2080))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_28 3463 608 (by decide +kernel)) (Block.ok.part holds41_29 0 2080 (by decide +kernel)))

theorem holds40_44 : Block.ok 12 data40_44 :=
  Block.pass (b := (Block.part data41_28 664 2799)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_28 664 2799 (by decide +kernel))

theorem holds40_43 : Block.ok 12 data40_43 :=
  Block.pass (b := (Block.add (Block.part data41_27 2096 1975) (Block.part data41_28 0 664))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_27 2096 1975 (by decide +kernel)) (Block.ok.part holds41_28 0 664 (by decide +kernel)))

theorem holds40_42 : Block.ok 12 data40_42 :=
  Block.pass (b := (Block.add (Block.part data41_26 3100 971) (Block.part data41_27 0 2096))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_26 3100 971 (by decide +kernel)) (Block.ok.part holds41_27 0 2096 (by decide +kernel)))

theorem holds40_41 : Block.ok 12 data40_41 :=
  Block.pass (b := (Block.part data41_26 230 2870)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_26 230 2870 (by decide +kernel))

theorem holds40_40 : Block.ok 12 data40_40 :=
  Block.pass (b := (Block.add (Block.part data41_25 1681 2390) (Block.part data41_26 0 230))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_25 1681 2390 (by decide +kernel)) (Block.ok.part holds41_26 0 230 (by decide +kernel)))

theorem holds40_39 : Block.ok 12 data40_39 :=
  Block.pass (b := (Block.add (Block.part data41_24 3758 313) (Block.part data41_25 0 1681))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_24 3758 313 (by decide +kernel)) (Block.ok.part holds41_25 0 1681 (by decide +kernel)))

theorem holds40_38 : Block.ok 12 data40_38 :=
  Block.pass (b := (Block.part data41_24 2036 1722)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_24 2036 1722 (by decide +kernel))

theorem holds40_37 : Block.ok 12 data40_37 :=
  Block.pass (b := (Block.part data41_24 198 1838)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_24 198 1838 (by decide +kernel))

theorem holds40_36 : Block.ok 12 data40_36 :=
  Block.pass (b := (Block.add (Block.part data41_23 1981 2090) (Block.part data41_24 0 198))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_23 1981 2090 (by decide +kernel)) (Block.ok.part holds41_24 0 198 (by decide +kernel)))

theorem holds40_35 : Block.ok 12 data40_35 :=
  Block.pass (b := (Block.add (Block.part data41_22 3537 534) (Block.part data41_23 0 1981))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_22 3537 534 (by decide +kernel)) (Block.ok.part holds41_23 0 1981 (by decide +kernel)))

theorem holds40_34 : Block.ok 12 data40_34 :=
  Block.pass (b := (Block.part data41_22 884 2653)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_22 884 2653 (by decide +kernel))

theorem holds40_33 : Block.ok 12 data40_33 :=
  Block.pass (b := (Block.add (Block.part data41_21 2287 1784) (Block.part data41_22 0 884))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_21 2287 1784 (by decide +kernel)) (Block.ok.part holds41_22 0 884 (by decide +kernel)))

theorem holds40_32 : Block.ok 12 data40_32 :=
  Block.pass (b := (Block.add (Block.part data41_20 3210 861) (Block.part data41_21 0 2287))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_20 3210 861 (by decide +kernel)) (Block.ok.part holds41_21 0 2287 (by decide +kernel)))

theorem holds40_31 : Block.ok 12 data40_31 :=
  Block.pass (b := (Block.add (Block.part data41_19 3874 197) (Block.part data41_20 0 3210))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_19 3874 197 (by decide +kernel)) (Block.ok.part holds41_20 0 3210 (by decide +kernel)))

theorem holds40_30 : Block.ok 12 data40_30 :=
  Block.pass (b := (Block.part data41_19 538 3336)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_19 538 3336 (by decide +kernel))

theorem holds40_29 : Block.ok 12 data40_29 :=
  Block.pass (b := (Block.add (Block.part data41_18 1285 2786) (Block.part data41_19 0 538))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_18 1285 2786 (by decide +kernel)) (Block.ok.part holds41_19 0 538 (by decide +kernel)))

theorem holds40_28 : Block.ok 12 data40_28 :=
  Block.pass (b := (Block.add (Block.part data41_17 2437 1634) (Block.part data41_18 0 1285))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_17 2437 1634 (by decide +kernel)) (Block.ok.part holds41_18 0 1285 (by decide +kernel)))

theorem holds40_27 : Block.ok 12 data40_27 :=
  Block.pass (b := (Block.add (Block.part data41_16 3850 222) (Block.part data41_17 0 2437))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_16 3850 222 (by decide +kernel)) (Block.ok.part holds41_17 0 2437 (by decide +kernel)))

theorem holds40_26 : Block.ok 12 data40_26 :=
  Block.pass (b := (Block.part data41_16 1605 2245)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_16 1605 2245 (by decide +kernel))

theorem holds40_25 : Block.ok 12 data40_25 :=
  Block.pass (b := (Block.add (Block.part data41_15 3457 614) (Block.part data41_16 0 1605))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_15 3457 614 (by decide +kernel)) (Block.ok.part holds41_16 0 1605 (by decide +kernel)))

theorem holds40_24 : Block.ok 12 data40_24 :=
  Block.pass (b := (Block.part data41_15 1050 2407)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_15 1050 2407 (by decide +kernel))

theorem holds40_23 : Block.ok 12 data40_23 :=
  Block.pass (b := (Block.add (Block.part data41_14 2960 1111) (Block.part data41_15 0 1050))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_14 2960 1111 (by decide +kernel)) (Block.ok.part holds41_15 0 1050 (by decide +kernel)))

theorem holds40_22 : Block.ok 12 data40_22 :=
  Block.pass (b := (Block.part data41_14 824 2136)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_14 824 2136 (by decide +kernel))

theorem holds40_21 : Block.ok 12 data40_21 :=
  Block.pass (b := (Block.add (Block.part data41_13 2954 1117) (Block.part data41_14 0 824))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_13 2954 1117 (by decide +kernel)) (Block.ok.part holds41_14 0 824 (by decide +kernel)))

theorem holds40_20 : Block.ok 12 data40_20 :=
  Block.pass (b := (Block.part data41_13 1019 1935)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_13 1019 1935 (by decide +kernel))

theorem holds40_19 : Block.ok 12 data40_19 :=
  Block.pass (b := (Block.add (Block.part data41_12 2663 1408) (Block.part data41_13 0 1019))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_12 2663 1408 (by decide +kernel)) (Block.ok.part holds41_13 0 1019 (by decide +kernel)))
