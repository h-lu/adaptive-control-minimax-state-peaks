module

public import PeakReview.Proofs.Edge16S090.Part00055

/-! Terminal root 16. The kernel checks every transition on 167,940 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S090
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_20 2052 1920) (Block.part data21_21 0 2342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2052 1920 (by decide +kernel)) (Block.ok.part holds21_21 0 2342 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_19 1797 2174) (Block.part data21_20 0 2052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 1797 2174 (by decide +kernel)) (Block.ok.part holds21_20 0 2052 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_18 1455 2517) (Block.part data21_19 0 1797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 1455 2517 (by decide +kernel)) (Block.ok.part holds21_19 0 1797 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_17 1116 2856) (Block.part data21_18 0 1455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 1116 2856 (by decide +kernel)) (Block.ok.part holds21_18 0 1455 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_16 915 3056) (Block.part data21_17 0 1116))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 915 3056 (by decide +kernel)) (Block.ok.part holds21_17 0 1116 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_15 785 3187) (Block.part data21_16 0 915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 785 3187 (by decide +kernel)) (Block.ok.part holds21_16 0 915 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_14 508 3464) (Block.part data21_15 0 785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 508 3464 (by decide +kernel)) (Block.ok.part holds21_15 0 785 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_13 189 3783) (Block.part data21_14 0 508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 189 3783 (by decide +kernel)) (Block.ok.part holds21_14 0 508 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_11 3720 252) (Block.add data21_12 (Block.part data21_13 0 189)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3720 252 (by decide +kernel)) (Block.ok.add holds21_12 (Block.ok.part holds21_13 0 189 (by decide +kernel))))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_10 3399 573) (Block.part data21_11 0 3720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3399 573 (by decide +kernel)) (Block.ok.part holds21_11 0 3720 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_9 3025 946) (Block.part data21_10 0 3399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3025 946 (by decide +kernel)) (Block.ok.part holds21_10 0 3399 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_8 2557 1415) (Block.part data21_9 0 3025))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2557 1415 (by decide +kernel)) (Block.ok.part holds21_9 0 3025 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_7 2276 1696) (Block.part data21_8 0 2557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 2276 1696 (by decide +kernel)) (Block.ok.part holds21_8 0 2557 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_6 1969 2002) (Block.part data21_7 0 2276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1969 2002 (by decide +kernel)) (Block.ok.part holds21_7 0 2276 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_5 1713 2259) (Block.part data21_6 0 1969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1713 2259 (by decide +kernel)) (Block.ok.part holds21_6 0 1969 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_4 1508 2464) (Block.part data21_5 0 1713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1508 2464 (by decide +kernel)) (Block.ok.part holds21_5 0 1713 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_3 1224 2747) (Block.part data21_4 0 1508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1224 2747 (by decide +kernel)) (Block.ok.part holds21_4 0 1508 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_2 793 3179) (Block.part data21_3 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 793 3179 (by decide +kernel)) (Block.ok.part holds21_3 0 1224 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_1 425 3547) (Block.part data21_2 0 793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 425 3547 (by decide +kernel)) (Block.ok.part holds21_2 0 793 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.add data21_0 (Block.part data21_1 0 425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds21_0 (Block.ok.part holds21_1 0 425 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_57 3811 165) data20_58)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 3811 165 (by decide +kernel)) holds20_58)

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_56 3393 583) (Block.part data20_57 0 3811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 3393 583 (by decide +kernel)) (Block.ok.part holds20_57 0 3811 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_55 2940 1036) (Block.part data20_56 0 3393))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 2940 1036 (by decide +kernel)) (Block.ok.part holds20_56 0 3393 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_54 2456 1520) (Block.part data20_55 0 2940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 2456 1520 (by decide +kernel)) (Block.ok.part holds20_55 0 2940 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_53 1913 2063) (Block.part data20_54 0 2456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 1913 2063 (by decide +kernel)) (Block.ok.part holds20_54 0 2456 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_52 1513 2463) (Block.part data20_53 0 1913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 1513 2463 (by decide +kernel)) (Block.ok.part holds20_53 0 1913 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_51 939 3037) (Block.part data20_52 0 1513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 939 3037 (by decide +kernel)) (Block.ok.part holds20_52 0 1513 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_50 453 3523) (Block.part data20_51 0 939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 453 3523 (by decide +kernel)) (Block.ok.part holds20_51 0 939 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_48 3941 35) (Block.add data20_49 (Block.part data20_50 0 453)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 3941 35 (by decide +kernel)) (Block.ok.add holds20_49 (Block.ok.part holds20_50 0 453 (by decide +kernel))))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_47 3370 606) (Block.part data20_48 0 3941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 3370 606 (by decide +kernel)) (Block.ok.part holds20_48 0 3941 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_46 2851 1125) (Block.part data20_47 0 3370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 2851 1125 (by decide +kernel)) (Block.ok.part holds20_47 0 3370 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_45 2306 1670) (Block.part data20_46 0 2851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 2306 1670 (by decide +kernel)) (Block.ok.part holds20_46 0 2851 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_44 1888 2088) (Block.part data20_45 0 2306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 1888 2088 (by decide +kernel)) (Block.ok.part holds20_45 0 2306 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_43 1441 2535) (Block.part data20_44 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 1441 2535 (by decide +kernel)) (Block.ok.part holds20_44 0 1888 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_42 991 2985) (Block.part data20_43 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 991 2985 (by decide +kernel)) (Block.ok.part holds20_43 0 1441 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_41 469 3507) (Block.part data20_42 0 991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 469 3507 (by decide +kernel)) (Block.ok.part holds20_42 0 991 (by decide +kernel)))

theorem holds19_34 : Block.ok 16 data19_34 :=
  Block.pass (b := (Block.add (Block.part data20_39 3888 87) (Block.add data20_40 (Block.part data20_41 0 469)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 3888 87 (by decide +kernel)) (Block.ok.add holds20_40 (Block.ok.part holds20_41 0 469 (by decide +kernel))))

theorem holds19_33 : Block.ok 16 data19_33 :=
  Block.pass (b := (Block.add (Block.part data20_38 3421 555) (Block.part data20_39 0 3888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 3421 555 (by decide +kernel)) (Block.ok.part holds20_39 0 3888 (by decide +kernel)))

theorem holds19_32 : Block.ok 16 data19_32 :=
  Block.pass (b := (Block.add (Block.part data20_37 2908 1068) (Block.part data20_38 0 3421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 2908 1068 (by decide +kernel)) (Block.ok.part holds20_38 0 3421 (by decide +kernel)))

theorem holds19_31 : Block.ok 16 data19_31 :=
  Block.pass (b := (Block.add (Block.part data20_36 2481 1495) (Block.part data20_37 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 2481 1495 (by decide +kernel)) (Block.ok.part holds20_37 0 2908 (by decide +kernel)))

theorem holds19_30 : Block.ok 16 data19_30 :=
  Block.pass (b := (Block.add (Block.part data20_35 1956 2020) (Block.part data20_36 0 2481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_35 1956 2020 (by decide +kernel)) (Block.ok.part holds20_36 0 2481 (by decide +kernel)))

theorem holds19_29 : Block.ok 16 data19_29 :=
  Block.pass (b := (Block.add (Block.part data20_34 1480 2496) (Block.part data20_35 0 1956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_34 1480 2496 (by decide +kernel)) (Block.ok.part holds20_35 0 1956 (by decide +kernel)))
