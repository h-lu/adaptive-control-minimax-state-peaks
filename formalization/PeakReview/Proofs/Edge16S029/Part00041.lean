module

public import PeakReview.Proofs.Edge16S029.Part00034

/-! Terminal root 16. The kernel checks every transition on 167,072 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S029
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.add (Block.part data22_12 3917 104) (Block.part data22_13 0 3242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_12 3917 104 (by decide +kernel)) (Block.ok.part holds22_13 0 3242 (by decide +kernel)))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.part data22_12 560 3357)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_12 560 3357 (by decide +kernel))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_11 1214 2808) (Block.part data22_12 0 560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 1214 2808 (by decide +kernel)) (Block.ok.part holds22_12 0 560 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_10 1906 2116) (Block.part data22_11 0 1214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 1906 2116 (by decide +kernel)) (Block.ok.part holds22_11 0 1214 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_9 2714 1307) (Block.part data22_10 0 1906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 2714 1307 (by decide +kernel)) (Block.ok.part holds22_10 0 1906 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.add (Block.part data22_8 3364 658) (Block.part data22_9 0 2714))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 3364 658 (by decide +kernel)) (Block.ok.part holds22_9 0 2714 (by decide +kernel)))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.part data22_8 38 3326)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_8 38 3326 (by decide +kernel))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_7 859 3162) (Block.part data22_8 0 38))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 859 3162 (by decide +kernel)) (Block.ok.part holds22_8 0 38 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_6 1662 2360) (Block.part data22_7 0 859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1662 2360 (by decide +kernel)) (Block.ok.part holds22_7 0 859 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.add (Block.part data22_5 2520 1502) (Block.part data22_6 0 1662))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2520 1502 (by decide +kernel)) (Block.ok.part holds22_6 0 1662 (by decide +kernel)))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 3479 542) (Block.part data22_5 0 2520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3479 542 (by decide +kernel)) (Block.ok.part holds22_5 0 2520 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.part data22_4 309 3170)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 309 3170 (by decide +kernel))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_3 1044 2978) (Block.part data22_4 0 309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 1044 2978 (by decide +kernel)) (Block.ok.part holds22_4 0 309 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_2 1876 2145) (Block.part data22_3 0 1044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1876 2145 (by decide +kernel)) (Block.ok.part holds22_3 0 1044 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 2687 1335) (Block.part data22_2 0 1876))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 2687 1335 (by decide +kernel)) (Block.ok.part holds22_2 0 1876 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3401 620) (Block.part data22_1 0 2687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3401 620 (by decide +kernel)) (Block.ok.part holds22_1 0 2687 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3401)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3401 (by decide +kernel))

theorem holds20_67 : Block.ok 16 data20_67 :=
  Block.pass (b := (Block.part data21_62 1014 2965)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_62 1014 2965 (by decide +kernel))

theorem holds20_66 : Block.ok 16 data20_66 :=
  Block.pass (b := (Block.add (Block.part data21_61 1872 2107) (Block.part data21_62 0 1014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_61 1872 2107 (by decide +kernel)) (Block.ok.part holds21_62 0 1014 (by decide +kernel)))

theorem holds20_65 : Block.ok 16 data20_65 :=
  Block.pass (b := (Block.add (Block.part data21_60 2538 1441) (Block.part data21_61 0 1872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_60 2538 1441 (by decide +kernel)) (Block.ok.part holds21_61 0 1872 (by decide +kernel)))

theorem holds20_64 : Block.ok 16 data20_64 :=
  Block.pass (b := (Block.add (Block.part data21_59 3043 936) (Block.part data21_60 0 2538))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_59 3043 936 (by decide +kernel)) (Block.ok.part holds21_60 0 2538 (by decide +kernel)))

theorem holds20_63 : Block.ok 16 data20_63 :=
  Block.pass (b := (Block.add (Block.part data21_58 3517 462) (Block.part data21_59 0 3043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_58 3517 462 (by decide +kernel)) (Block.ok.part holds21_59 0 3043 (by decide +kernel)))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.add (Block.part data21_57 3968 11) (Block.part data21_58 0 3517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_57 3968 11 (by decide +kernel)) (Block.ok.part holds21_58 0 3517 (by decide +kernel)))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.part data21_57 339 3629)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_57 339 3629 (by decide +kernel))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part data21_56 677 3301) (Block.part data21_57 0 339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 677 3301 (by decide +kernel)) (Block.ok.part holds21_57 0 339 (by decide +kernel)))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.add (Block.part data21_55 1048 2931) (Block.part data21_56 0 677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 1048 2931 (by decide +kernel)) (Block.ok.part holds21_56 0 677 (by decide +kernel)))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_54 1461 2518) (Block.part data21_55 0 1048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 1461 2518 (by decide +kernel)) (Block.ok.part holds21_55 0 1048 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_53 1929 2050) (Block.part data21_54 0 1461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 1929 2050 (by decide +kernel)) (Block.ok.part holds21_54 0 1461 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_52 2258 1721) (Block.part data21_53 0 1929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 2258 1721 (by decide +kernel)) (Block.ok.part holds21_53 0 1929 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_51 2577 1402) (Block.part data21_52 0 2258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 2577 1402 (by decide +kernel)) (Block.ok.part holds21_52 0 2258 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_50 2872 1106) (Block.part data21_51 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 2872 1106 (by decide +kernel)) (Block.ok.part holds21_51 0 2577 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_49 3071 908) (Block.part data21_50 0 2872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 3071 908 (by decide +kernel)) (Block.ok.part holds21_50 0 2872 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_48 3199 780) (Block.part data21_49 0 3071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 3199 780 (by decide +kernel)) (Block.ok.part holds21_49 0 3071 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_47 3268 711) (Block.part data21_48 0 3199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 3268 711 (by decide +kernel)) (Block.ok.part holds21_48 0 3199 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_46 3258 721) (Block.part data21_47 0 3268))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 3258 721 (by decide +kernel)) (Block.ok.part holds21_47 0 3268 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_45 3346 633) (Block.part data21_46 0 3258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 3346 633 (by decide +kernel)) (Block.ok.part holds21_46 0 3258 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_44 3455 523) (Block.part data21_45 0 3346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 3455 523 (by decide +kernel)) (Block.ok.part holds21_45 0 3346 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_43 3619 360) (Block.part data21_44 0 3455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 3619 360 (by decide +kernel)) (Block.ok.part holds21_44 0 3455 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_42 3693 286) (Block.part data21_43 0 3619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 3693 286 (by decide +kernel)) (Block.ok.part holds21_43 0 3619 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_41 3686 293) (Block.part data21_42 0 3693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 3686 293 (by decide +kernel)) (Block.ok.part holds21_42 0 3693 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_40 3723 256) (Block.part data21_41 0 3686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 3723 256 (by decide +kernel)) (Block.ok.part holds21_41 0 3686 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_39 3835 144) (Block.part data21_40 0 3723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 3835 144 (by decide +kernel)) (Block.ok.part holds21_40 0 3723 (by decide +kernel)))
