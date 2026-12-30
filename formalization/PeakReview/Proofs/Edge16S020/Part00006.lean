module

public import PeakReview.Proofs.Edge16S020S000.Part00015
public import PeakReview.Proofs.Edge16S020S001.Part00012
public import PeakReview.Proofs.Edge16S020S002.Part00011
public import PeakReview.Proofs.Edge16S020S003.Part00014
public import PeakReview.Proofs.Edge16S020S004.Part00016
public import PeakReview.Proofs.Edge16S020S005.Part00014
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S020.Data

/-! Terminal root 16. The kernel checks every transition on 168,261 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds22_73 : Block.ok 16 data22_73 :=
  Block.pass (b := (Block.part Edge16S020S005.data0_12 775 2977)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S020S005.holds0_12 775 2977 (by decide +kernel))

theorem holds22_72 : Block.ok 16 data22_72 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S005.data0_11 1205 2546) (Block.part Edge16S020S005.data0_12 0 775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S005.holds0_11 1205 2546 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_12 0 775 (by decide +kernel)))

theorem holds22_71 : Block.ok 16 data22_71 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S005.data0_10 1379 2372) (Block.part Edge16S020S005.data0_11 0 1205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S005.holds0_10 1379 2372 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_11 0 1205 (by decide +kernel)))

theorem holds22_70 : Block.ok 16 data22_70 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S005.data0_9 1506 2245) (Block.part Edge16S020S005.data0_10 0 1379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S005.holds0_9 1506 2245 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_10 0 1379 (by decide +kernel)))

theorem holds22_69 : Block.ok 16 data22_69 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S005.data0_8 1740 2011) (Block.part Edge16S020S005.data0_9 0 1506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S005.holds0_8 1740 2011 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_9 0 1506 (by decide +kernel)))

theorem holds22_68 : Block.ok 16 data22_68 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S005.data0_7 1884 1867) (Block.part Edge16S020S005.data0_8 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S005.holds0_7 1884 1867 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_8 0 1740 (by decide +kernel)))

theorem holds22_67 : Block.ok 16 data22_67 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S005.data0_6 1946 1806) (Block.part Edge16S020S005.data0_7 0 1884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S005.holds0_6 1946 1806 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_7 0 1884 (by decide +kernel)))

theorem holds22_66 : Block.ok 16 data22_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S005.data0_5 1976 1775) (Block.part Edge16S020S005.data0_6 0 1946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S005.holds0_5 1976 1775 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_6 0 1946 (by decide +kernel)))

theorem holds22_65 : Block.ok 16 data22_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S005.data0_4 1930 1821) (Block.part Edge16S020S005.data0_5 0 1976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S005.holds0_4 1930 1821 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_5 0 1976 (by decide +kernel)))

theorem holds22_64 : Block.ok 16 data22_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S005.data0_3 1894 1857) (Block.part Edge16S020S005.data0_4 0 1930))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S005.holds0_3 1894 1857 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_4 0 1930 (by decide +kernel)))

theorem holds22_63 : Block.ok 16 data22_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S005.data0_2 1740 2011) (Block.part Edge16S020S005.data0_3 0 1894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S005.holds0_2 1740 2011 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_3 0 1894 (by decide +kernel)))

theorem holds22_62 : Block.ok 16 data22_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S005.data0_1 1670 2081) (Block.part Edge16S020S005.data0_2 0 1740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S005.holds0_1 1670 2081 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_2 0 1740 (by decide +kernel)))

theorem holds22_61 : Block.ok 16 data22_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S005.data0_0 1613 2138) (Block.part Edge16S020S005.data0_1 0 1670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S005.holds0_0 1613 2138 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_1 0 1670 (by decide +kernel)))

theorem holds22_60 : Block.ok 16 data22_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S004.data0_12 1484 2268) (Block.part Edge16S020S005.data0_0 0 1613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S004.holds0_12 1484 2268 (by decide +kernel)) (Block.ok.part Edge16S020S005.holds0_0 0 1613 (by decide +kernel)))

theorem holds22_59 : Block.ok 16 data22_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S004.data0_11 1125 2626) (Block.part Edge16S020S004.data0_12 0 1484))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S004.holds0_11 1125 2626 (by decide +kernel)) (Block.ok.part Edge16S020S004.holds0_12 0 1484 (by decide +kernel)))

theorem holds22_58 : Block.ok 16 data22_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S004.data0_10 754 2997) (Block.part Edge16S020S004.data0_11 0 1125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S004.holds0_10 754 2997 (by decide +kernel)) (Block.ok.part Edge16S020S004.holds0_11 0 1125 (by decide +kernel)))

theorem holds22_57 : Block.ok 16 data22_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S004.data0_9 339 3412) (Block.part Edge16S020S004.data0_10 0 754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S004.holds0_9 339 3412 (by decide +kernel)) (Block.ok.part Edge16S020S004.holds0_10 0 754 (by decide +kernel)))

theorem holds22_56 : Block.ok 16 data22_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S004.data0_7 3706 45) (Block.add Edge16S020S004.data0_8 (Block.part Edge16S020S004.data0_9 0 339)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S004.holds0_7 3706 45 (by decide +kernel)) (Block.ok.add Edge16S020S004.holds0_8 (Block.ok.part Edge16S020S004.holds0_9 0 339 (by decide +kernel))))

theorem holds22_55 : Block.ok 16 data22_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S004.data0_6 3329 422) (Block.part Edge16S020S004.data0_7 0 3706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S004.holds0_6 3329 422 (by decide +kernel)) (Block.ok.part Edge16S020S004.holds0_7 0 3706 (by decide +kernel)))

theorem holds22_54 : Block.ok 16 data22_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S004.data0_5 3090 661) (Block.part Edge16S020S004.data0_6 0 3329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S004.holds0_5 3090 661 (by decide +kernel)) (Block.ok.part Edge16S020S004.holds0_6 0 3329 (by decide +kernel)))

theorem holds22_53 : Block.ok 16 data22_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S004.data0_4 2826 925) (Block.part Edge16S020S004.data0_5 0 3090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S004.holds0_4 2826 925 (by decide +kernel)) (Block.ok.part Edge16S020S004.holds0_5 0 3090 (by decide +kernel)))

theorem holds22_52 : Block.ok 16 data22_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S004.data0_3 2622 1129) (Block.part Edge16S020S004.data0_4 0 2826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S004.holds0_3 2622 1129 (by decide +kernel)) (Block.ok.part Edge16S020S004.holds0_4 0 2826 (by decide +kernel)))

theorem holds22_51 : Block.ok 16 data22_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S004.data0_2 2464 1287) (Block.part Edge16S020S004.data0_3 0 2622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S004.holds0_2 2464 1287 (by decide +kernel)) (Block.ok.part Edge16S020S004.holds0_3 0 2622 (by decide +kernel)))

theorem holds22_50 : Block.ok 16 data22_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S004.data0_1 2205 1546) (Block.part Edge16S020S004.data0_2 0 2464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S004.holds0_1 2205 1546 (by decide +kernel)) (Block.ok.part Edge16S020S004.holds0_2 0 2464 (by decide +kernel)))

theorem holds22_49 : Block.ok 16 data22_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S004.data0_0 1978 1773) (Block.part Edge16S020S004.data0_1 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S004.holds0_0 1978 1773 (by decide +kernel)) (Block.ok.part Edge16S020S004.holds0_1 0 2205 (by decide +kernel)))

theorem holds22_48 : Block.ok 16 data22_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S003.data0_12 1779 1973) (Block.part Edge16S020S004.data0_0 0 1978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S003.holds0_12 1779 1973 (by decide +kernel)) (Block.ok.part Edge16S020S004.holds0_0 0 1978 (by decide +kernel)))

theorem holds22_47 : Block.ok 16 data22_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S003.data0_11 1537 2214) (Block.part Edge16S020S003.data0_12 0 1779))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S003.holds0_11 1537 2214 (by decide +kernel)) (Block.ok.part Edge16S020S003.holds0_12 0 1779 (by decide +kernel)))

theorem holds22_46 : Block.ok 16 data22_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S003.data0_10 1212 2539) (Block.part Edge16S020S003.data0_11 0 1537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S003.holds0_10 1212 2539 (by decide +kernel)) (Block.ok.part Edge16S020S003.holds0_11 0 1537 (by decide +kernel)))

theorem holds22_45 : Block.ok 16 data22_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S003.data0_9 889 2862) (Block.part Edge16S020S003.data0_10 0 1212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S003.holds0_9 889 2862 (by decide +kernel)) (Block.ok.part Edge16S020S003.holds0_10 0 1212 (by decide +kernel)))

theorem holds22_44 : Block.ok 16 data22_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S003.data0_8 491 3260) (Block.part Edge16S020S003.data0_9 0 889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S003.holds0_8 491 3260 (by decide +kernel)) (Block.ok.part Edge16S020S003.holds0_9 0 889 (by decide +kernel)))

theorem holds22_43 : Block.ok 16 data22_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S003.data0_7 111 3640) (Block.part Edge16S020S003.data0_8 0 491))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S003.holds0_7 111 3640 (by decide +kernel)) (Block.ok.part Edge16S020S003.holds0_8 0 491 (by decide +kernel)))

theorem holds22_42 : Block.ok 16 data22_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S003.data0_5 3535 216) (Block.add Edge16S020S003.data0_6 (Block.part Edge16S020S003.data0_7 0 111)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S003.holds0_5 3535 216 (by decide +kernel)) (Block.ok.add Edge16S020S003.holds0_6 (Block.ok.part Edge16S020S003.holds0_7 0 111 (by decide +kernel))))

theorem holds22_41 : Block.ok 16 data22_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S003.data0_4 3195 556) (Block.part Edge16S020S003.data0_5 0 3535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S003.holds0_4 3195 556 (by decide +kernel)) (Block.ok.part Edge16S020S003.holds0_5 0 3535 (by decide +kernel)))

theorem holds22_40 : Block.ok 16 data22_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S003.data0_3 2903 848) (Block.part Edge16S020S003.data0_4 0 3195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S003.holds0_3 2903 848 (by decide +kernel)) (Block.ok.part Edge16S020S003.holds0_4 0 3195 (by decide +kernel)))

theorem holds22_39 : Block.ok 16 data22_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S003.data0_2 2503 1248) (Block.part Edge16S020S003.data0_3 0 2903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S003.holds0_2 2503 1248 (by decide +kernel)) (Block.ok.part Edge16S020S003.holds0_3 0 2903 (by decide +kernel)))

theorem holds22_38 : Block.ok 16 data22_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S003.data0_1 2019 1732) (Block.part Edge16S020S003.data0_2 0 2503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S003.holds0_1 2019 1732 (by decide +kernel)) (Block.ok.part Edge16S020S003.holds0_2 0 2503 (by decide +kernel)))

theorem holds22_37 : Block.ok 16 data22_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S003.data0_0 1508 2243) (Block.part Edge16S020S003.data0_1 0 2019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S003.holds0_0 1508 2243 (by decide +kernel)) (Block.ok.part Edge16S020S003.holds0_1 0 2019 (by decide +kernel)))

theorem holds22_36 : Block.ok 16 data22_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S002.data0_12 1197 2555) (Block.part Edge16S020S003.data0_0 0 1508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S002.holds0_12 1197 2555 (by decide +kernel)) (Block.ok.part Edge16S020S003.holds0_0 0 1508 (by decide +kernel)))

theorem holds22_35 : Block.ok 16 data22_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S002.data0_11 940 2811) (Block.part Edge16S020S002.data0_12 0 1197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S002.holds0_11 940 2811 (by decide +kernel)) (Block.ok.part Edge16S020S002.holds0_12 0 1197 (by decide +kernel)))

theorem holds22_34 : Block.ok 16 data22_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S002.data0_10 535 3216) (Block.part Edge16S020S002.data0_11 0 940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S002.holds0_10 535 3216 (by decide +kernel)) (Block.ok.part Edge16S020S002.holds0_11 0 940 (by decide +kernel)))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S002.data0_9 201 3550) (Block.part Edge16S020S002.data0_10 0 535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S002.holds0_9 201 3550 (by decide +kernel)) (Block.ok.part Edge16S020S002.holds0_10 0 535 (by decide +kernel)))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S020S002.data0_7 3693 58) (Block.add Edge16S020S002.data0_8 (Block.part Edge16S020S002.data0_9 0 201)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S020S002.holds0_7 3693 58 (by decide +kernel)) (Block.ok.add Edge16S020S002.holds0_8 (Block.ok.part Edge16S020S002.holds0_9 0 201 (by decide +kernel))))
