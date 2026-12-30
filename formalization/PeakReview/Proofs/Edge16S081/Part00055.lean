module

public import PeakReview.Proofs.Edge16S081.Part00048

/-! Terminal root 16. The kernel checks every transition on 168,882 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_4 2623 1350) (Block.part data22_5 0 2666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2623 1350 (by decide +kernel)) (Block.ok.part holds22_5 0 2666 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 2805 1169) (Block.part data22_4 0 2623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2805 1169 (by decide +kernel)) (Block.ok.part holds22_4 0 2623 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 2978 995) (Block.part data22_3 0 2805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2978 995 (by decide +kernel)) (Block.ok.part holds22_3 0 2805 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 3255 719) (Block.part data22_2 0 2978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3255 719 (by decide +kernel)) (Block.ok.part holds22_2 0 2978 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3575 398) (Block.part data22_1 0 3255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3575 398 (by decide +kernel)) (Block.ok.part holds22_1 0 3255 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3575)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3575 (by decide +kernel))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.part data21_54 692 3296)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_54 692 3296 (by decide +kernel))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_53 1224 2763) (Block.part data21_54 0 692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 1224 2763 (by decide +kernel)) (Block.ok.part holds21_54 0 692 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_52 1663 2324) (Block.part data21_53 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 1663 2324 (by decide +kernel)) (Block.ok.part holds21_53 0 1224 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_51 1971 2017) (Block.part data21_52 0 1663))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 1971 2017 (by decide +kernel)) (Block.ok.part holds21_52 0 1663 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_50 2134 1853) (Block.part data21_51 0 1971))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 2134 1853 (by decide +kernel)) (Block.ok.part holds21_51 0 1971 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_49 2426 1561) (Block.part data21_50 0 2134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 2426 1561 (by decide +kernel)) (Block.ok.part holds21_50 0 2134 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_48 2729 1259) (Block.part data21_49 0 2426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 2729 1259 (by decide +kernel)) (Block.ok.part holds21_49 0 2426 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_47 2945 1042) (Block.part data21_48 0 2729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 2945 1042 (by decide +kernel)) (Block.ok.part holds21_48 0 2729 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_46 3056 931) (Block.part data21_47 0 2945))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 3056 931 (by decide +kernel)) (Block.ok.part holds21_47 0 2945 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_45 3122 866) (Block.part data21_46 0 3056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 3122 866 (by decide +kernel)) (Block.ok.part holds21_46 0 3056 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_44 3332 655) (Block.part data21_45 0 3122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 3332 655 (by decide +kernel)) (Block.ok.part holds21_45 0 3122 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_43 3774 213) (Block.part data21_44 0 3332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 3774 213 (by decide +kernel)) (Block.ok.part holds21_44 0 3332 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_42 3921 67) (Block.part data21_43 0 3774))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 3921 67 (by decide +kernel)) (Block.ok.part holds21_43 0 3774 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_41 3924 63) (Block.part data21_42 0 3921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 3924 63 (by decide +kernel)) (Block.ok.part holds21_42 0 3921 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.part data21_41 7 3917)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_41 7 3917 (by decide +kernel))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_39 3933 55) (Block.add data21_40 (Block.part data21_41 0 7)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 3933 55 (by decide +kernel)) (Block.ok.add holds21_40 (Block.ok.part holds21_41 0 7 (by decide +kernel))))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_38 3824 163) (Block.part data21_39 0 3933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 3824 163 (by decide +kernel)) (Block.ok.part holds21_39 0 3933 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_37 3799 188) (Block.part data21_38 0 3824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 3799 188 (by decide +kernel)) (Block.ok.part holds21_38 0 3824 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.part data21_37 158 3641)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_37 158 3641 (by decide +kernel))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_36 531 3457) (Block.part data21_37 0 158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 531 3457 (by decide +kernel)) (Block.ok.part holds21_37 0 158 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_35 726 3261) (Block.part data21_36 0 531))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 726 3261 (by decide +kernel)) (Block.ok.part holds21_36 0 531 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_34 894 3093) (Block.part data21_35 0 726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 894 3093 (by decide +kernel)) (Block.ok.part holds21_35 0 726 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_33 863 3125) (Block.part data21_34 0 894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 863 3125 (by decide +kernel)) (Block.ok.part holds21_34 0 894 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_32 951 3036) (Block.part data21_33 0 863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 951 3036 (by decide +kernel)) (Block.ok.part holds21_33 0 863 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_31 875 3112) (Block.part data21_32 0 951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 875 3112 (by decide +kernel)) (Block.ok.part holds21_32 0 951 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_30 654 3334) (Block.part data21_31 0 875))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 654 3334 (by decide +kernel)) (Block.ok.part holds21_31 0 875 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_29 472 3515) (Block.part data21_30 0 654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 472 3515 (by decide +kernel)) (Block.ok.part holds21_30 0 654 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_28 271 3716) (Block.part data21_29 0 472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 271 3716 (by decide +kernel)) (Block.ok.part holds21_29 0 472 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_26 3869 118) (Block.add data21_27 (Block.part data21_28 0 271)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 3869 118 (by decide +kernel)) (Block.ok.add holds21_27 (Block.ok.part holds21_28 0 271 (by decide +kernel))))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_25 3517 470) (Block.part data21_26 0 3869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 3517 470 (by decide +kernel)) (Block.ok.part holds21_26 0 3869 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_24 3063 925) (Block.part data21_25 0 3517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 3063 925 (by decide +kernel)) (Block.ok.part holds21_25 0 3517 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_23 2650 1337) (Block.part data21_24 0 3063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 2650 1337 (by decide +kernel)) (Block.ok.part holds21_24 0 3063 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_22 2194 1793) (Block.part data21_23 0 2650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 2194 1793 (by decide +kernel)) (Block.ok.part holds21_23 0 2650 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_21 1747 2241) (Block.part data21_22 0 2194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 1747 2241 (by decide +kernel)) (Block.ok.part holds21_22 0 2194 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_20 1366 2621) (Block.part data21_21 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 1366 2621 (by decide +kernel)) (Block.ok.part holds21_21 0 1747 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_19 1051 2936) (Block.part data21_20 0 1366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 1051 2936 (by decide +kernel)) (Block.ok.part holds21_20 0 1366 (by decide +kernel)))
