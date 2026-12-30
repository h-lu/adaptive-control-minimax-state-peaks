module

public import PeakReview.Proofs.Press12.Part00192

/-! Terminal root 12. The kernel checks every transition on 146,156 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds31_65 : Block.ok 12 data31_65 :=
  Block.pass (b := (Block.add (Block.part data32_76 3356 716) (Block.part data32_77 0 3928))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_76 3356 716 (by decide +kernel)) (Block.ok.part holds32_77 0 3928 (by decide +kernel)))

theorem holds31_64 : Block.ok 12 data31_64 :=
  Block.pass (b := (Block.add (Block.part data32_75 2812 1260) (Block.part data32_76 0 3356))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_75 2812 1260 (by decide +kernel)) (Block.ok.part holds32_76 0 3356 (by decide +kernel)))

theorem holds31_63 : Block.ok 12 data31_63 :=
  Block.pass (b := (Block.add (Block.part data32_74 2199 1873) (Block.part data32_75 0 2812))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_74 2199 1873 (by decide +kernel)) (Block.ok.part holds32_75 0 2812 (by decide +kernel)))

theorem holds31_62 : Block.ok 12 data31_62 :=
  Block.pass (b := (Block.add (Block.part data32_73 1502 2570) (Block.part data32_74 0 2199))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_73 1502 2570 (by decide +kernel)) (Block.ok.part holds32_74 0 2199 (by decide +kernel)))

theorem holds31_61 : Block.ok 12 data31_61 :=
  Block.pass (b := (Block.add (Block.part data32_72 798 3274) (Block.part data32_73 0 1502))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_72 798 3274 (by decide +kernel)) (Block.ok.part holds32_73 0 1502 (by decide +kernel)))

theorem holds31_60 : Block.ok 12 data31_60 :=
  Block.pass (b := (Block.add (Block.part data32_71 43 4029) (Block.part data32_72 0 798))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_71 43 4029 (by decide +kernel)) (Block.ok.part holds32_72 0 798 (by decide +kernel)))

theorem holds31_59 : Block.ok 12 data31_59 :=
  Block.pass (b := (Block.add (Block.part data32_69 3276 796) (Block.add data32_70 (Block.part data32_71 0 43)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_69 3276 796 (by decide +kernel)) (Block.ok.add holds32_70 (Block.ok.part holds32_71 0 43 (by decide +kernel))))

theorem holds31_58 : Block.ok 12 data31_58 :=
  Block.pass (b := (Block.add (Block.part data32_68 2358 1714) (Block.part data32_69 0 3276))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_68 2358 1714 (by decide +kernel)) (Block.ok.part holds32_69 0 3276 (by decide +kernel)))

theorem holds31_57 : Block.ok 12 data31_57 :=
  Block.pass (b := (Block.add (Block.part data32_67 1535 2537) (Block.part data32_68 0 2358))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_67 1535 2537 (by decide +kernel)) (Block.ok.part holds32_68 0 2358 (by decide +kernel)))

theorem holds31_56 : Block.ok 12 data31_56 :=
  Block.pass (b := (Block.add (Block.part data32_66 741 3331) (Block.part data32_67 0 1535))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_66 741 3331 (by decide +kernel)) (Block.ok.part holds32_67 0 1535 (by decide +kernel)))

theorem holds31_55 : Block.ok 12 data31_55 :=
  Block.pass (b := (Block.add (Block.part data32_64 4009 62) (Block.add data32_65 (Block.part data32_66 0 741)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_64 4009 62 (by decide +kernel)) (Block.ok.add holds32_65 (Block.ok.part holds32_66 0 741 (by decide +kernel))))

theorem holds31_54 : Block.ok 12 data31_54 :=
  Block.pass (b := (Block.add (Block.part data32_63 3199 873) (Block.part data32_64 0 4009))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_63 3199 873 (by decide +kernel)) (Block.ok.part holds32_64 0 4009 (by decide +kernel)))

theorem holds31_53 : Block.ok 12 data31_53 :=
  Block.pass (b := (Block.add (Block.part data32_62 2505 1567) (Block.part data32_63 0 3199))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_62 2505 1567 (by decide +kernel)) (Block.ok.part holds32_63 0 3199 (by decide +kernel)))

theorem holds31_52 : Block.ok 12 data31_52 :=
  Block.pass (b := (Block.add (Block.part data32_61 1763 2309) (Block.part data32_62 0 2505))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_61 1763 2309 (by decide +kernel)) (Block.ok.part holds32_62 0 2505 (by decide +kernel)))

theorem holds31_51 : Block.ok 12 data31_51 :=
  Block.pass (b := (Block.add (Block.part data32_60 967 3105) (Block.part data32_61 0 1763))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_60 967 3105 (by decide +kernel)) (Block.ok.part holds32_61 0 1763 (by decide +kernel)))

theorem holds31_50 : Block.ok 12 data31_50 :=
  Block.pass (b := (Block.add (Block.part data32_59 194 3878) (Block.part data32_60 0 967))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_59 194 3878 (by decide +kernel)) (Block.ok.part holds32_60 0 967 (by decide +kernel)))

theorem holds31_49 : Block.ok 12 data31_49 :=
  Block.pass (b := (Block.add (Block.part data32_57 3430 642) (Block.add data32_58 (Block.part data32_59 0 194)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_57 3430 642 (by decide +kernel)) (Block.ok.add holds32_58 (Block.ok.part holds32_59 0 194 (by decide +kernel))))

theorem holds31_48 : Block.ok 12 data31_48 :=
  Block.pass (b := (Block.add (Block.part data32_56 2563 1509) (Block.part data32_57 0 3430))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_56 2563 1509 (by decide +kernel)) (Block.ok.part holds32_57 0 3430 (by decide +kernel)))

theorem holds31_47 : Block.ok 12 data31_47 :=
  Block.pass (b := (Block.add (Block.part data32_55 1680 2392) (Block.part data32_56 0 2563))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_55 1680 2392 (by decide +kernel)) (Block.ok.part holds32_56 0 2563 (by decide +kernel)))

theorem holds31_46 : Block.ok 12 data31_46 :=
  Block.pass (b := (Block.add (Block.part data32_54 962 3110) (Block.part data32_55 0 1680))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_54 962 3110 (by decide +kernel)) (Block.ok.part holds32_55 0 1680 (by decide +kernel)))

theorem holds31_45 : Block.ok 12 data31_45 :=
  Block.pass (b := (Block.add (Block.part data32_53 223 3849) (Block.part data32_54 0 962))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_53 223 3849 (by decide +kernel)) (Block.ok.part holds32_54 0 962 (by decide +kernel)))

theorem holds31_44 : Block.ok 12 data31_44 :=
  Block.pass (b := (Block.add (Block.part data32_51 3552 520) (Block.add data32_52 (Block.part data32_53 0 223)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_51 3552 520 (by decide +kernel)) (Block.ok.add holds32_52 (Block.ok.part holds32_53 0 223 (by decide +kernel))))

theorem holds31_43 : Block.ok 12 data31_43 :=
  Block.pass (b := (Block.add (Block.part data32_50 2969 1103) (Block.part data32_51 0 3552))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_50 2969 1103 (by decide +kernel)) (Block.ok.part holds32_51 0 3552 (by decide +kernel)))

theorem holds31_42 : Block.ok 12 data31_42 :=
  Block.pass (b := (Block.add (Block.part data32_49 2478 1594) (Block.part data32_50 0 2969))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_49 2478 1594 (by decide +kernel)) (Block.ok.part holds32_50 0 2969 (by decide +kernel)))

theorem holds31_41 : Block.ok 12 data31_41 :=
  Block.pass (b := (Block.add (Block.part data32_48 1940 2132) (Block.part data32_49 0 2478))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_48 1940 2132 (by decide +kernel)) (Block.ok.part holds32_49 0 2478 (by decide +kernel)))

theorem holds31_40 : Block.ok 12 data31_40 :=
  Block.pass (b := (Block.add (Block.part data32_47 1335 2737) (Block.part data32_48 0 1940))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_47 1335 2737 (by decide +kernel)) (Block.ok.part holds32_48 0 1940 (by decide +kernel)))

theorem holds31_39 : Block.ok 12 data31_39 :=
  Block.pass (b := (Block.add (Block.part data32_46 566 3506) (Block.part data32_47 0 1335))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_46 566 3506 (by decide +kernel)) (Block.ok.part holds32_47 0 1335 (by decide +kernel)))

theorem holds31_38 : Block.ok 12 data31_38 :=
  Block.pass (b := (Block.add (Block.part data32_44 3963 109) (Block.add data32_45 (Block.part data32_46 0 566)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_44 3963 109 (by decide +kernel)) (Block.ok.add holds32_45 (Block.ok.part holds32_46 0 566 (by decide +kernel))))

theorem holds31_37 : Block.ok 12 data31_37 :=
  Block.pass (b := (Block.add (Block.part data32_43 3464 607) (Block.part data32_44 0 3963))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_43 3464 607 (by decide +kernel)) (Block.ok.part holds32_44 0 3963 (by decide +kernel)))

theorem holds31_36 : Block.ok 12 data31_36 :=
  Block.pass (b := (Block.add (Block.part data32_42 2955 1117) (Block.part data32_43 0 3464))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_42 2955 1117 (by decide +kernel)) (Block.ok.part holds32_43 0 3464 (by decide +kernel)))

theorem holds31_35 : Block.ok 12 data31_35 :=
  Block.pass (b := (Block.add (Block.part data32_41 2409 1663) (Block.part data32_42 0 2955))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_41 2409 1663 (by decide +kernel)) (Block.ok.part holds32_42 0 2955 (by decide +kernel)))

theorem holds31_34 : Block.ok 12 data31_34 :=
  Block.pass (b := (Block.add (Block.part data32_40 1883 2189) (Block.part data32_41 0 2409))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_40 1883 2189 (by decide +kernel)) (Block.ok.part holds32_41 0 2409 (by decide +kernel)))

theorem holds31_33 : Block.ok 12 data31_33 :=
  Block.pass (b := (Block.add (Block.part data32_39 1255 2817) (Block.part data32_40 0 1883))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_39 1255 2817 (by decide +kernel)) (Block.ok.part holds32_40 0 1883 (by decide +kernel)))

theorem holds31_32 : Block.ok 12 data31_32 :=
  Block.pass (b := (Block.add (Block.part data32_38 462 3610) (Block.part data32_39 0 1255))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_38 462 3610 (by decide +kernel)) (Block.ok.part holds32_39 0 1255 (by decide +kernel)))

theorem holds31_31 : Block.ok 12 data31_31 :=
  Block.pass (b := (Block.add (Block.part data32_36 3748 324) (Block.add data32_37 (Block.part data32_38 0 462)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_36 3748 324 (by decide +kernel)) (Block.ok.add holds32_37 (Block.ok.part holds32_38 0 462 (by decide +kernel))))

theorem holds31_30 : Block.ok 12 data31_30 :=
  Block.pass (b := (Block.add (Block.part data32_35 3095 977) (Block.part data32_36 0 3748))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_35 3095 977 (by decide +kernel)) (Block.ok.part holds32_36 0 3748 (by decide +kernel)))
