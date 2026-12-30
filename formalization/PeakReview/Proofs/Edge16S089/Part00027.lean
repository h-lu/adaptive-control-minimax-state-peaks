module

public import PeakReview.Proofs.Edge16S089.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,219 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_77 : Block.ok 16 data20_77 :=
  Block.pass (b := (Block.add (Block.part data21_64 3058 933) (Block.part data21_65 0 2204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_64 3058 933 (by decide +kernel)) (Block.ok.part holds21_65 0 2204 (by decide +kernel)))

theorem holds20_76 : Block.ok 16 data20_76 :=
  Block.pass (b := (Block.add (Block.part data21_63 3876 116) (Block.part data21_64 0 3058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_63 3876 116 (by decide +kernel)) (Block.ok.part holds21_64 0 3058 (by decide +kernel)))

theorem holds20_75 : Block.ok 16 data20_75 :=
  Block.pass (b := (Block.part data21_63 668 3208)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_63 668 3208 (by decide +kernel))

theorem holds20_74 : Block.ok 16 data20_74 :=
  Block.pass (b := (Block.add (Block.part data21_62 1509 2483) (Block.part data21_63 0 668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_62 1509 2483 (by decide +kernel)) (Block.ok.part holds21_63 0 668 (by decide +kernel)))

theorem holds20_73 : Block.ok 16 data20_73 :=
  Block.pass (b := (Block.add (Block.part data21_61 2246 1745) (Block.part data21_62 0 1509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_61 2246 1745 (by decide +kernel)) (Block.ok.part holds21_62 0 1509 (by decide +kernel)))

theorem holds20_72 : Block.ok 16 data20_72 :=
  Block.pass (b := (Block.add (Block.part data21_60 2963 1029) (Block.part data21_61 0 2246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_60 2963 1029 (by decide +kernel)) (Block.ok.part holds21_61 0 2246 (by decide +kernel)))

theorem holds20_71 : Block.ok 16 data20_71 :=
  Block.pass (b := (Block.add (Block.part data21_59 3619 372) (Block.part data21_60 0 2963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_59 3619 372 (by decide +kernel)) (Block.ok.part holds21_60 0 2963 (by decide +kernel)))

theorem holds20_70 : Block.ok 16 data20_70 :=
  Block.pass (b := (Block.part data21_59 214 3405)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_59 214 3405 (by decide +kernel))

theorem holds20_69 : Block.ok 16 data20_69 :=
  Block.pass (b := (Block.add (Block.part data21_58 871 3121) (Block.part data21_59 0 214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_58 871 3121 (by decide +kernel)) (Block.ok.part holds21_59 0 214 (by decide +kernel)))

theorem holds20_68 : Block.ok 16 data20_68 :=
  Block.pass (b := (Block.add (Block.part data21_57 1576 2416) (Block.part data21_58 0 871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_57 1576 2416 (by decide +kernel)) (Block.ok.part holds21_58 0 871 (by decide +kernel)))

theorem holds20_67 : Block.ok 16 data20_67 :=
  Block.pass (b := (Block.add (Block.part data21_56 2207 1784) (Block.part data21_57 0 1576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_56 2207 1784 (by decide +kernel)) (Block.ok.part holds21_57 0 1576 (by decide +kernel)))

theorem holds20_66 : Block.ok 16 data20_66 :=
  Block.pass (b := (Block.add (Block.part data21_55 3016 976) (Block.part data21_56 0 2207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_55 3016 976 (by decide +kernel)) (Block.ok.part holds21_56 0 2207 (by decide +kernel)))

theorem holds20_65 : Block.ok 16 data20_65 :=
  Block.pass (b := (Block.add (Block.part data21_54 3725 266) (Block.part data21_55 0 3016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_54 3725 266 (by decide +kernel)) (Block.ok.part holds21_55 0 3016 (by decide +kernel)))

theorem holds20_64 : Block.ok 16 data20_64 :=
  Block.pass (b := (Block.part data21_54 574 3151)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_54 574 3151 (by decide +kernel))

theorem holds20_63 : Block.ok 16 data20_63 :=
  Block.pass (b := (Block.add (Block.part data21_53 1365 2627) (Block.part data21_54 0 574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_53 1365 2627 (by decide +kernel)) (Block.ok.part holds21_54 0 574 (by decide +kernel)))

theorem holds20_62 : Block.ok 16 data20_62 :=
  Block.pass (b := (Block.add (Block.part data21_52 2185 1807) (Block.part data21_53 0 1365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_52 2185 1807 (by decide +kernel)) (Block.ok.part holds21_53 0 1365 (by decide +kernel)))

theorem holds20_61 : Block.ok 16 data20_61 :=
  Block.pass (b := (Block.add (Block.part data21_51 2838 1153) (Block.part data21_52 0 2185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_51 2838 1153 (by decide +kernel)) (Block.ok.part holds21_52 0 2185 (by decide +kernel)))

theorem holds20_60 : Block.ok 16 data20_60 :=
  Block.pass (b := (Block.add (Block.part data21_50 3450 542) (Block.part data21_51 0 2838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_50 3450 542 (by decide +kernel)) (Block.ok.part holds21_51 0 2838 (by decide +kernel)))

theorem holds20_59 : Block.ok 16 data20_59 :=
  Block.pass (b := (Block.part data21_50 94 3356)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_50 94 3356 (by decide +kernel))

theorem holds20_58 : Block.ok 16 data20_58 :=
  Block.pass (b := (Block.add (Block.part data21_49 788 3204) (Block.part data21_50 0 94))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_49 788 3204 (by decide +kernel)) (Block.ok.part holds21_50 0 94 (by decide +kernel)))

theorem holds20_57 : Block.ok 16 data20_57 :=
  Block.pass (b := (Block.add (Block.part data21_48 1491 2500) (Block.part data21_49 0 788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_48 1491 2500 (by decide +kernel)) (Block.ok.part holds21_49 0 788 (by decide +kernel)))

theorem holds20_56 : Block.ok 16 data20_56 :=
  Block.pass (b := (Block.add (Block.part data21_47 2172 1820) (Block.part data21_48 0 1491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_47 2172 1820 (by decide +kernel)) (Block.ok.part holds21_48 0 1491 (by decide +kernel)))

theorem holds20_55 : Block.ok 16 data20_55 :=
  Block.pass (b := (Block.add (Block.part data21_46 2955 1036) (Block.part data21_47 0 2172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_46 2955 1036 (by decide +kernel)) (Block.ok.part holds21_47 0 2172 (by decide +kernel)))

theorem holds20_54 : Block.ok 16 data20_54 :=
  Block.pass (b := (Block.add (Block.part data21_45 3797 195) (Block.part data21_46 0 2955))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_45 3797 195 (by decide +kernel)) (Block.ok.part holds21_46 0 2955 (by decide +kernel)))

theorem holds20_53 : Block.ok 16 data20_53 :=
  Block.pass (b := (Block.part data21_45 590 3207)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_45 590 3207 (by decide +kernel))

theorem holds20_52 : Block.ok 16 data20_52 :=
  Block.pass (b := (Block.add (Block.part data21_44 1336 2656) (Block.part data21_45 0 590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_44 1336 2656 (by decide +kernel)) (Block.ok.part holds21_45 0 590 (by decide +kernel)))

theorem holds20_51 : Block.ok 16 data20_51 :=
  Block.pass (b := (Block.add (Block.part data21_43 2043 1948) (Block.part data21_44 0 1336))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_43 2043 1948 (by decide +kernel)) (Block.ok.part holds21_44 0 1336 (by decide +kernel)))

theorem holds20_50 : Block.ok 16 data20_50 :=
  Block.pass (b := (Block.add (Block.part data21_42 2789 1203) (Block.part data21_43 0 2043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_42 2789 1203 (by decide +kernel)) (Block.ok.part holds21_43 0 2043 (by decide +kernel)))

theorem holds20_49 : Block.ok 16 data20_49 :=
  Block.pass (b := (Block.add (Block.part data21_41 3704 287) (Block.part data21_42 0 2789))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_41 3704 287 (by decide +kernel)) (Block.ok.part holds21_42 0 2789 (by decide +kernel)))

theorem holds20_48 : Block.ok 16 data20_48 :=
  Block.pass (b := (Block.part data21_41 318 3386)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_41 318 3386 (by decide +kernel))

theorem holds20_47 : Block.ok 16 data20_47 :=
  Block.pass (b := (Block.add (Block.part data21_40 1069 2923) (Block.part data21_41 0 318))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_40 1069 2923 (by decide +kernel)) (Block.ok.part holds21_41 0 318 (by decide +kernel)))

theorem holds20_46 : Block.ok 16 data20_46 :=
  Block.pass (b := (Block.add (Block.part data21_39 1933 2059) (Block.part data21_40 0 1069))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_39 1933 2059 (by decide +kernel)) (Block.ok.part holds21_40 0 1069 (by decide +kernel)))

theorem holds20_45 : Block.ok 16 data20_45 :=
  Block.pass (b := (Block.add (Block.part data21_38 2907 1084) (Block.part data21_39 0 1933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_38 2907 1084 (by decide +kernel)) (Block.ok.part holds21_39 0 1933 (by decide +kernel)))

theorem holds20_44 : Block.ok 16 data20_44 :=
  Block.pass (b := (Block.add (Block.part data21_37 3900 92) (Block.part data21_38 0 2907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_37 3900 92 (by decide +kernel)) (Block.ok.part holds21_38 0 2907 (by decide +kernel)))

theorem holds20_43 : Block.ok 16 data20_43 :=
  Block.pass (b := (Block.part data21_37 900 3000)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_37 900 3000 (by decide +kernel))

theorem holds20_42 : Block.ok 16 data20_42 :=
  Block.pass (b := (Block.add (Block.part data21_36 1811 2180) (Block.part data21_37 0 900))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_36 1811 2180 (by decide +kernel)) (Block.ok.part holds21_37 0 900 (by decide +kernel)))

theorem holds20_41 : Block.ok 16 data20_41 :=
  Block.pass (b := (Block.add (Block.part data21_35 2692 1300) (Block.part data21_36 0 1811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_35 2692 1300 (by decide +kernel)) (Block.ok.part holds21_36 0 1811 (by decide +kernel)))

theorem holds20_40 : Block.ok 16 data20_40 :=
  Block.pass (b := (Block.add (Block.part data21_34 3471 521) (Block.part data21_35 0 2692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_34 3471 521 (by decide +kernel)) (Block.ok.part holds21_35 0 2692 (by decide +kernel)))

theorem holds20_39 : Block.ok 16 data20_39 :=
  Block.pass (b := (Block.part data21_34 247 3224)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_34 247 3224 (by decide +kernel))

theorem holds20_38 : Block.ok 16 data20_38 :=
  Block.pass (b := (Block.add (Block.part data21_33 1031 2960) (Block.part data21_34 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_33 1031 2960 (by decide +kernel)) (Block.ok.part holds21_34 0 247 (by decide +kernel)))

theorem holds20_37 : Block.ok 16 data20_37 :=
  Block.pass (b := (Block.add (Block.part data21_32 1688 2304) (Block.part data21_33 0 1031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_32 1688 2304 (by decide +kernel)) (Block.ok.part holds21_33 0 1031 (by decide +kernel)))

theorem holds20_36 : Block.ok 16 data20_36 :=
  Block.pass (b := (Block.add (Block.part data21_31 2027 1965) (Block.part data21_32 0 1688))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 2027 1965 (by decide +kernel)) (Block.ok.part holds21_32 0 1688 (by decide +kernel)))
