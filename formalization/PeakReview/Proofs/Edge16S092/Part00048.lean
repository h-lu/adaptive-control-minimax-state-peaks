module

public import PeakReview.Proofs.Edge16S092.Part00041

/-! Terminal root 16. The kernel checks every transition on 167,984 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 3541 426) (Block.part data22_1 0 2978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 3541 426 (by decide +kernel)) (Block.ok.part holds22_1 0 2978 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 3541)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 3541 (by decide +kernel))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_55 3490 512) data21_56)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 3490 512 (by decide +kernel)) holds21_56)

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_54 2886 1117) (Block.part data21_55 0 3490))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 2886 1117 (by decide +kernel)) (Block.ok.part holds21_55 0 3490 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_53 2320 1682) (Block.part data21_54 0 2886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 2320 1682 (by decide +kernel)) (Block.ok.part holds21_54 0 2886 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_52 1666 2337) (Block.part data21_53 0 2320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 1666 2337 (by decide +kernel)) (Block.ok.part holds21_53 0 2320 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.add (Block.part data21_51 1251 2751) (Block.part data21_52 0 1666))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 1251 2751 (by decide +kernel)) (Block.ok.part holds21_52 0 1666 (by decide +kernel)))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_50 789 3213) (Block.part data21_51 0 1251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 789 3213 (by decide +kernel)) (Block.ok.part holds21_51 0 1251 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_49 277 3726) (Block.part data21_50 0 789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 277 3726 (by decide +kernel)) (Block.ok.part holds21_50 0 789 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_47 3667 336) (Block.add data21_48 (Block.part data21_49 0 277)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 3667 336 (by decide +kernel)) (Block.ok.add holds21_48 (Block.ok.part holds21_49 0 277 (by decide +kernel))))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_46 3020 982) (Block.part data21_47 0 3667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 3020 982 (by decide +kernel)) (Block.ok.part holds21_47 0 3667 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.add (Block.part data21_45 2476 1527) (Block.part data21_46 0 3020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 2476 1527 (by decide +kernel)) (Block.ok.part holds21_46 0 3020 (by decide +kernel)))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_44 1949 2053) (Block.part data21_45 0 2476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 1949 2053 (by decide +kernel)) (Block.ok.part holds21_45 0 2476 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_43 1590 2412) (Block.part data21_44 0 1949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 1590 2412 (by decide +kernel)) (Block.ok.part holds21_44 0 1949 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_42 1278 2725) (Block.part data21_43 0 1590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 1278 2725 (by decide +kernel)) (Block.ok.part holds21_43 0 1590 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_41 843 3159) (Block.part data21_42 0 1278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 843 3159 (by decide +kernel)) (Block.ok.part holds21_42 0 1278 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.add (Block.part data21_40 559 3444) (Block.part data21_41 0 843))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 559 3444 (by decide +kernel)) (Block.ok.part holds21_41 0 843 (by decide +kernel)))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_39 369 3633) (Block.part data21_40 0 559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 369 3633 (by decide +kernel)) (Block.ok.part holds21_40 0 559 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_38 126 3876) (Block.part data21_39 0 369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 126 3876 (by decide +kernel)) (Block.ok.part holds21_39 0 369 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_36 3918 84) (Block.add data21_37 (Block.part data21_38 0 126)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 3918 84 (by decide +kernel)) (Block.ok.add holds21_37 (Block.ok.part holds21_38 0 126 (by decide +kernel))))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.add (Block.part data21_35 3626 377) (Block.part data21_36 0 3918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 3626 377 (by decide +kernel)) (Block.ok.part holds21_36 0 3918 (by decide +kernel)))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_34 3468 534) (Block.part data21_35 0 3626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 3468 534 (by decide +kernel)) (Block.ok.part holds21_35 0 3626 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_33 3307 696) (Block.part data21_34 0 3468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 3307 696 (by decide +kernel)) (Block.ok.part holds21_34 0 3468 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_32 3163 839) (Block.part data21_33 0 3307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 3163 839 (by decide +kernel)) (Block.ok.part holds21_33 0 3307 (by decide +kernel)))

theorem holds20_35 : Block.ok 16 data20_35 :=
  Block.pass (b := (Block.add (Block.part data21_31 3006 996) (Block.part data21_32 0 3163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 3006 996 (by decide +kernel)) (Block.ok.part holds21_32 0 3163 (by decide +kernel)))

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_30 2952 1051) (Block.part data21_31 0 3006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 2952 1051 (by decide +kernel)) (Block.ok.part holds21_31 0 3006 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_29 2959 1043) (Block.part data21_30 0 2952))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 2959 1043 (by decide +kernel)) (Block.ok.part holds21_30 0 2952 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_28 2948 1055) (Block.part data21_29 0 2959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 2948 1055 (by decide +kernel)) (Block.ok.part holds21_29 0 2959 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_27 2958 1044) (Block.part data21_28 0 2948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 2958 1044 (by decide +kernel)) (Block.ok.part holds21_28 0 2948 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_26 3002 1001) (Block.part data21_27 0 2958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 3002 1001 (by decide +kernel)) (Block.ok.part holds21_27 0 2958 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_25 3040 962) (Block.part data21_26 0 3002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 3040 962 (by decide +kernel)) (Block.ok.part holds21_26 0 3002 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_24 3251 751) (Block.part data21_25 0 3040))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 3251 751 (by decide +kernel)) (Block.ok.part holds21_25 0 3040 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_23 3290 713) (Block.part data21_24 0 3251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 3290 713 (by decide +kernel)) (Block.ok.part holds21_24 0 3251 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_22 3513 489) (Block.part data21_23 0 3290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3513 489 (by decide +kernel)) (Block.ok.part holds21_23 0 3290 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_21 3645 358) (Block.part data21_22 0 3513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 3645 358 (by decide +kernel)) (Block.ok.part holds21_22 0 3513 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_20 3754 248) (Block.part data21_21 0 3645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 3754 248 (by decide +kernel)) (Block.ok.part holds21_21 0 3645 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_19 3833 169) (Block.part data21_20 0 3754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 3833 169 (by decide +kernel)) (Block.ok.part holds21_20 0 3754 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.part data21_19 23 3810)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_19 23 3810 (by decide +kernel))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_18 324 3679) (Block.part data21_19 0 23))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 324 3679 (by decide +kernel)) (Block.ok.part holds21_19 0 23 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_17 607 3395) (Block.part data21_18 0 324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 607 3395 (by decide +kernel)) (Block.ok.part holds21_18 0 324 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_16 871 3132) (Block.part data21_17 0 607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 871 3132 (by decide +kernel)) (Block.ok.part holds21_17 0 607 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_15 1265 2737) (Block.part data21_16 0 871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1265 2737 (by decide +kernel)) (Block.ok.part holds21_16 0 871 (by decide +kernel)))
