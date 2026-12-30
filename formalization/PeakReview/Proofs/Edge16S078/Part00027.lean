module

public import PeakReview.Proofs.Edge16S078.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,667 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S078
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds19_76 : Block.ok 16 data19_76 :=
  Block.pass (b := (Block.add (Block.part data20_77 3641 382) (Block.part data20_78 0 3716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_77 3641 382 (by decide +kernel)) (Block.ok.part holds20_78 0 3716 (by decide +kernel)))

theorem holds19_75 : Block.ok 16 data19_75 :=
  Block.pass (b := (Block.add (Block.part data20_76 3517 506) (Block.part data20_77 0 3641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_76 3517 506 (by decide +kernel)) (Block.ok.part holds20_77 0 3641 (by decide +kernel)))

theorem holds19_74 : Block.ok 16 data19_74 :=
  Block.pass (b := (Block.add (Block.part data20_75 3262 760) (Block.part data20_76 0 3517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_75 3262 760 (by decide +kernel)) (Block.ok.part holds20_76 0 3517 (by decide +kernel)))

theorem holds19_73 : Block.ok 16 data19_73 :=
  Block.pass (b := (Block.add (Block.part data20_74 3323 700) (Block.part data20_75 0 3262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_74 3323 700 (by decide +kernel)) (Block.ok.part holds20_75 0 3262 (by decide +kernel)))

theorem holds19_72 : Block.ok 16 data19_72 :=
  Block.pass (b := (Block.add (Block.part data20_73 3224 799) (Block.part data20_74 0 3323))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_73 3224 799 (by decide +kernel)) (Block.ok.part holds20_74 0 3323 (by decide +kernel)))

theorem holds19_71 : Block.ok 16 data19_71 :=
  Block.pass (b := (Block.add (Block.part data20_72 2968 1054) (Block.part data20_73 0 3224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_72 2968 1054 (by decide +kernel)) (Block.ok.part holds20_73 0 3224 (by decide +kernel)))

theorem holds19_70 : Block.ok 16 data19_70 :=
  Block.pass (b := (Block.add (Block.part data20_71 2720 1303) (Block.part data20_72 0 2968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_71 2720 1303 (by decide +kernel)) (Block.ok.part holds20_72 0 2968 (by decide +kernel)))

theorem holds19_69 : Block.ok 16 data19_69 :=
  Block.pass (b := (Block.add (Block.part data20_70 2543 1480) (Block.part data20_71 0 2720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_70 2543 1480 (by decide +kernel)) (Block.ok.part holds20_71 0 2720 (by decide +kernel)))

theorem holds19_68 : Block.ok 16 data19_68 :=
  Block.pass (b := (Block.add (Block.part data20_69 2452 1570) (Block.part data20_70 0 2543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_69 2452 1570 (by decide +kernel)) (Block.ok.part holds20_70 0 2543 (by decide +kernel)))

theorem holds19_67 : Block.ok 16 data19_67 :=
  Block.pass (b := (Block.add (Block.part data20_68 2352 1671) (Block.part data20_69 0 2452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_68 2352 1671 (by decide +kernel)) (Block.ok.part holds20_69 0 2452 (by decide +kernel)))

theorem holds19_66 : Block.ok 16 data19_66 :=
  Block.pass (b := (Block.add (Block.part data20_67 2288 1735) (Block.part data20_68 0 2352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_67 2288 1735 (by decide +kernel)) (Block.ok.part holds20_68 0 2352 (by decide +kernel)))

theorem holds19_65 : Block.ok 16 data19_65 :=
  Block.pass (b := (Block.add (Block.part data20_66 2204 1818) (Block.part data20_67 0 2288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_66 2204 1818 (by decide +kernel)) (Block.ok.part holds20_67 0 2288 (by decide +kernel)))

theorem holds19_64 : Block.ok 16 data19_64 :=
  Block.pass (b := (Block.add (Block.part data20_65 2156 1867) (Block.part data20_66 0 2204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_65 2156 1867 (by decide +kernel)) (Block.ok.part holds20_66 0 2204 (by decide +kernel)))

theorem holds19_63 : Block.ok 16 data19_63 :=
  Block.pass (b := (Block.add (Block.part data20_64 2172 1851) (Block.part data20_65 0 2156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_64 2172 1851 (by decide +kernel)) (Block.ok.part holds20_65 0 2156 (by decide +kernel)))

theorem holds19_62 : Block.ok 16 data19_62 :=
  Block.pass (b := (Block.add (Block.part data20_63 2081 1941) (Block.part data20_64 0 2172))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_63 2081 1941 (by decide +kernel)) (Block.ok.part holds20_64 0 2172 (by decide +kernel)))

theorem holds19_61 : Block.ok 16 data19_61 :=
  Block.pass (b := (Block.add (Block.part data20_62 1899 2124) (Block.part data20_63 0 2081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_62 1899 2124 (by decide +kernel)) (Block.ok.part holds20_63 0 2081 (by decide +kernel)))

theorem holds19_60 : Block.ok 16 data19_60 :=
  Block.pass (b := (Block.add (Block.part data20_61 1847 2176) (Block.part data20_62 0 1899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_61 1847 2176 (by decide +kernel)) (Block.ok.part holds20_62 0 1899 (by decide +kernel)))

theorem holds19_59 : Block.ok 16 data19_59 :=
  Block.pass (b := (Block.add (Block.part data20_60 1812 2210) (Block.part data20_61 0 1847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_60 1812 2210 (by decide +kernel)) (Block.ok.part holds20_61 0 1847 (by decide +kernel)))

theorem holds19_58 : Block.ok 16 data19_58 :=
  Block.pass (b := (Block.add (Block.part data20_59 1838 2185) (Block.part data20_60 0 1812))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_59 1838 2185 (by decide +kernel)) (Block.ok.part holds20_60 0 1812 (by decide +kernel)))

theorem holds19_57 : Block.ok 16 data19_57 :=
  Block.pass (b := (Block.add (Block.part data20_58 1886 2137) (Block.part data20_59 0 1838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_58 1886 2137 (by decide +kernel)) (Block.ok.part holds20_59 0 1838 (by decide +kernel)))

theorem holds19_56 : Block.ok 16 data19_56 :=
  Block.pass (b := (Block.add (Block.part data20_57 1957 2065) (Block.part data20_58 0 1886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_57 1957 2065 (by decide +kernel)) (Block.ok.part holds20_58 0 1886 (by decide +kernel)))

theorem holds19_55 : Block.ok 16 data19_55 :=
  Block.pass (b := (Block.add (Block.part data20_56 1847 2176) (Block.part data20_57 0 1957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_56 1847 2176 (by decide +kernel)) (Block.ok.part holds20_57 0 1957 (by decide +kernel)))

theorem holds19_54 : Block.ok 16 data19_54 :=
  Block.pass (b := (Block.add (Block.part data20_55 1722 2301) (Block.part data20_56 0 1847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_55 1722 2301 (by decide +kernel)) (Block.ok.part holds20_56 0 1847 (by decide +kernel)))

theorem holds19_53 : Block.ok 16 data19_53 :=
  Block.pass (b := (Block.add (Block.part data20_54 1594 2428) (Block.part data20_55 0 1722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_54 1594 2428 (by decide +kernel)) (Block.ok.part holds20_55 0 1722 (by decide +kernel)))

theorem holds19_52 : Block.ok 16 data19_52 :=
  Block.pass (b := (Block.add (Block.part data20_53 1473 2550) (Block.part data20_54 0 1594))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_53 1473 2550 (by decide +kernel)) (Block.ok.part holds20_54 0 1594 (by decide +kernel)))

theorem holds19_51 : Block.ok 16 data19_51 :=
  Block.pass (b := (Block.add (Block.part data20_52 1434 2589) (Block.part data20_53 0 1473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_52 1434 2589 (by decide +kernel)) (Block.ok.part holds20_53 0 1473 (by decide +kernel)))

theorem holds19_50 : Block.ok 16 data19_50 :=
  Block.pass (b := (Block.add (Block.part data20_51 1514 2508) (Block.part data20_52 0 1434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_51 1514 2508 (by decide +kernel)) (Block.ok.part holds20_52 0 1434 (by decide +kernel)))

theorem holds19_49 : Block.ok 16 data19_49 :=
  Block.pass (b := (Block.add (Block.part data20_50 1513 2510) (Block.part data20_51 0 1514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_50 1513 2510 (by decide +kernel)) (Block.ok.part holds20_51 0 1514 (by decide +kernel)))

theorem holds19_48 : Block.ok 16 data19_48 :=
  Block.pass (b := (Block.add (Block.part data20_49 1576 2447) (Block.part data20_50 0 1513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_49 1576 2447 (by decide +kernel)) (Block.ok.part holds20_50 0 1513 (by decide +kernel)))

theorem holds19_47 : Block.ok 16 data19_47 :=
  Block.pass (b := (Block.add (Block.part data20_48 1602 2420) (Block.part data20_49 0 1576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_48 1602 2420 (by decide +kernel)) (Block.ok.part holds20_49 0 1576 (by decide +kernel)))

theorem holds19_46 : Block.ok 16 data19_46 :=
  Block.pass (b := (Block.add (Block.part data20_47 1686 2337) (Block.part data20_48 0 1602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_47 1686 2337 (by decide +kernel)) (Block.ok.part holds20_48 0 1602 (by decide +kernel)))

theorem holds19_45 : Block.ok 16 data19_45 :=
  Block.pass (b := (Block.add (Block.part data20_46 1691 2332) (Block.part data20_47 0 1686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_46 1691 2332 (by decide +kernel)) (Block.ok.part holds20_47 0 1686 (by decide +kernel)))

theorem holds19_44 : Block.ok 16 data19_44 :=
  Block.pass (b := (Block.add (Block.part data20_45 1757 2265) (Block.part data20_46 0 1691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_45 1757 2265 (by decide +kernel)) (Block.ok.part holds20_46 0 1691 (by decide +kernel)))

theorem holds19_43 : Block.ok 16 data19_43 :=
  Block.pass (b := (Block.add (Block.part data20_44 1925 2098) (Block.part data20_45 0 1757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_44 1925 2098 (by decide +kernel)) (Block.ok.part holds20_45 0 1757 (by decide +kernel)))

theorem holds19_42 : Block.ok 16 data19_42 :=
  Block.pass (b := (Block.add (Block.part data20_43 2061 1962) (Block.part data20_44 0 1925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_43 2061 1962 (by decide +kernel)) (Block.ok.part holds20_44 0 1925 (by decide +kernel)))

theorem holds19_41 : Block.ok 16 data19_41 :=
  Block.pass (b := (Block.add (Block.part data20_42 2228 1794) (Block.part data20_43 0 2061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_42 2228 1794 (by decide +kernel)) (Block.ok.part holds20_43 0 2061 (by decide +kernel)))

theorem holds19_40 : Block.ok 16 data19_40 :=
  Block.pass (b := (Block.add (Block.part data20_41 2383 1640) (Block.part data20_42 0 2228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_41 2383 1640 (by decide +kernel)) (Block.ok.part holds20_42 0 2228 (by decide +kernel)))

theorem holds19_39 : Block.ok 16 data19_39 :=
  Block.pass (b := (Block.add (Block.part data20_40 2434 1589) (Block.part data20_41 0 2383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_40 2434 1589 (by decide +kernel)) (Block.ok.part holds20_41 0 2383 (by decide +kernel)))

theorem holds19_38 : Block.ok 16 data19_38 :=
  Block.pass (b := (Block.add (Block.part data20_39 2362 1660) (Block.part data20_40 0 2434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_39 2362 1660 (by decide +kernel)) (Block.ok.part holds20_40 0 2434 (by decide +kernel)))

theorem holds19_37 : Block.ok 16 data19_37 :=
  Block.pass (b := (Block.add (Block.part data20_38 2147 1876) (Block.part data20_39 0 2362))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_38 2147 1876 (by decide +kernel)) (Block.ok.part holds20_39 0 2362 (by decide +kernel)))

theorem holds19_36 : Block.ok 16 data19_36 :=
  Block.pass (b := (Block.add (Block.part data20_37 1947 2076) (Block.part data20_38 0 2147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_37 1947 2076 (by decide +kernel)) (Block.ok.part holds20_38 0 2147 (by decide +kernel)))

theorem holds19_35 : Block.ok 16 data19_35 :=
  Block.pass (b := (Block.add (Block.part data20_36 1762 2260) (Block.part data20_37 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_36 1762 2260 (by decide +kernel)) (Block.ok.part holds20_37 0 1947 (by decide +kernel)))
