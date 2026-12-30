module

public import PeakReview.Proofs.Edge16S078.Part00006

/-! Terminal root 16. The kernel checks every transition on 168,952 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_8 451 3326) (Block.part Edge16S078S004.data0_9 0 272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_8 451 3326 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_9 0 272 (by decide +kernel)))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_7 548 3230) (Block.part Edge16S078S004.data0_8 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_7 548 3230 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_8 0 451 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_6 704 3073) (Block.part Edge16S078S004.data0_7 0 548))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_6 704 3073 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_7 0 548 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_5 877 2901) (Block.part Edge16S078S004.data0_6 0 704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_5 877 2901 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_6 0 704 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_4 993 2784) (Block.part Edge16S078S004.data0_5 0 877))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_4 993 2784 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_5 0 877 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_3 1153 2625) (Block.part Edge16S078S004.data0_4 0 993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_3 1153 2625 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_4 0 993 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_2 1208 2569) (Block.part Edge16S078S004.data0_3 0 1153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_2 1208 2569 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_3 0 1153 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_1 1293 2485) (Block.part Edge16S078S004.data0_2 0 1208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_1 1293 2485 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_2 0 1208 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S004.data0_0 1392 2385) (Block.part Edge16S078S004.data0_1 0 1293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S004.holds0_0 1392 2385 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_1 0 1293 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_12 1539 2239) (Block.part Edge16S078S004.data0_0 0 1392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_12 1539 2239 (by decide +kernel)) (Block.ok.part Edge16S078S004.holds0_0 0 1392 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_11 1669 2109) (Block.part Edge16S078S003.data0_12 0 1539))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_11 1669 2109 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_12 0 1539 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_10 1842 1935) (Block.part Edge16S078S003.data0_11 0 1669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_10 1842 1935 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_11 0 1669 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_9 2091 1687) (Block.part Edge16S078S003.data0_10 0 1842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_9 2091 1687 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_10 0 1842 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_8 2414 1363) (Block.part Edge16S078S003.data0_9 0 2091))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_8 2414 1363 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_9 0 2091 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_7 2636 1142) (Block.part Edge16S078S003.data0_8 0 2414))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_7 2636 1142 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_8 0 2414 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_6 2791 986) (Block.part Edge16S078S003.data0_7 0 2636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_6 2791 986 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_7 0 2636 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_5 3028 750) (Block.part Edge16S078S003.data0_6 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_5 3028 750 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_6 0 2791 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_4 3444 333) (Block.part Edge16S078S003.data0_5 0 3028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_4 3444 333 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_5 0 3028 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.part Edge16S078S003.data0_4 197 3247)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S078S003.holds0_4 197 3247 (by decide +kernel))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_3 502 3276) (Block.part Edge16S078S003.data0_4 0 197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_3 502 3276 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_4 0 197 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_2 705 3072) (Block.part Edge16S078S003.data0_3 0 502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_2 705 3072 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_3 0 502 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_1 741 3037) (Block.part Edge16S078S003.data0_2 0 705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_1 741 3037 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_2 0 705 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S003.data0_0 727 3050) (Block.part Edge16S078S003.data0_1 0 741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S003.holds0_0 727 3050 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_1 0 741 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S002.data0_12 660 3118) (Block.part Edge16S078S003.data0_0 0 727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S002.holds0_12 660 3118 (by decide +kernel)) (Block.ok.part Edge16S078S003.holds0_0 0 727 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S002.data0_11 538 3240) (Block.part Edge16S078S002.data0_12 0 660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S002.holds0_11 538 3240 (by decide +kernel)) (Block.ok.part Edge16S078S002.holds0_12 0 660 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S002.data0_10 369 3408) (Block.part Edge16S078S002.data0_11 0 538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S002.holds0_10 369 3408 (by decide +kernel)) (Block.ok.part Edge16S078S002.holds0_11 0 538 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S002.data0_9 176 3602) (Block.part Edge16S078S002.data0_10 0 369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S002.holds0_9 176 3602 (by decide +kernel)) (Block.ok.part Edge16S078S002.holds0_10 0 369 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S002.data0_7 3712 66) (Block.add Edge16S078S002.data0_8 (Block.part Edge16S078S002.data0_9 0 176)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S002.holds0_7 3712 66 (by decide +kernel)) (Block.ok.add Edge16S078S002.holds0_8 (Block.ok.part Edge16S078S002.holds0_9 0 176 (by decide +kernel))))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S002.data0_6 3545 232) (Block.part Edge16S078S002.data0_7 0 3712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S002.holds0_6 3545 232 (by decide +kernel)) (Block.ok.part Edge16S078S002.holds0_7 0 3712 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S002.data0_5 3641 137) (Block.part Edge16S078S002.data0_6 0 3545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S002.holds0_5 3641 137 (by decide +kernel)) (Block.ok.part Edge16S078S002.holds0_6 0 3545 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S002.data0_4 3633 144) (Block.part Edge16S078S002.data0_5 0 3641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S002.holds0_4 3633 144 (by decide +kernel)) (Block.ok.part Edge16S078S002.holds0_5 0 3641 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S002.data0_3 3594 184) (Block.part Edge16S078S002.data0_4 0 3633))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S002.holds0_3 3594 184 (by decide +kernel)) (Block.ok.part Edge16S078S002.holds0_4 0 3633 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S002.data0_2 3581 196) (Block.part Edge16S078S002.data0_3 0 3594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S002.holds0_2 3581 196 (by decide +kernel)) (Block.ok.part Edge16S078S002.holds0_3 0 3594 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S002.data0_1 3398 380) (Block.part Edge16S078S002.data0_2 0 3581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S002.holds0_1 3398 380 (by decide +kernel)) (Block.ok.part Edge16S078S002.holds0_2 0 3581 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S002.data0_0 3080 697) (Block.part Edge16S078S002.data0_1 0 3398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S002.holds0_0 3080 697 (by decide +kernel)) (Block.ok.part Edge16S078S002.holds0_1 0 3398 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_12 2593 1185) (Block.part Edge16S078S002.data0_0 0 3080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_12 2593 1185 (by decide +kernel)) (Block.ok.part Edge16S078S002.holds0_0 0 3080 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_11 2305 1473) (Block.part Edge16S078S001.data0_12 0 2593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_11 2305 1473 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_12 0 2593 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_10 2149 1628) (Block.part Edge16S078S001.data0_11 0 2305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_10 2149 1628 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_11 0 2305 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_9 2090 1688) (Block.part Edge16S078S001.data0_10 0 2149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_9 2090 1688 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_10 0 2149 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_8 2004 1773) (Block.part Edge16S078S001.data0_9 0 2090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_8 2004 1773 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_9 0 2090 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_7 1955 1823) (Block.part Edge16S078S001.data0_8 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_7 1955 1823 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_8 0 2004 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S078S001.data0_6 1742 2035) (Block.part Edge16S078S001.data0_7 0 1955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S078S001.holds0_6 1742 2035 (by decide +kernel)) (Block.ok.part Edge16S078S001.holds0_7 0 1955 (by decide +kernel)))
