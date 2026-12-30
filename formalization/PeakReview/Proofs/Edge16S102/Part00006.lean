module

public import PeakReview.Proofs.Edge16S102S000.Part00006
public import PeakReview.Proofs.Edge16S102S001.Part00006
public import PeakReview.Proofs.Edge16S102S002.Part00007
public import PeakReview.Proofs.Edge16S102S003.Part00008
public import PeakReview.Proofs.Edge16S102S004.Part00009
public import PeakReview.Proofs.Edge16S102S005.Part00009
public import PeakReview.Proofs.Edge16S102S006.Part00008
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S102.Data

/-! Terminal root 16. The kernel checks every transition on 168,850 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S102
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds25_77 : Block.ok 16 data25_77 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S006.data0_11 2647 1301) Edge16S102S006.data0_12)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S006.holds0_11 2647 1301 (by decide +kernel)) Edge16S102S006.holds0_12)

theorem holds25_76 : Block.ok 16 data25_76 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S006.data0_10 1041 2907) (Block.part Edge16S102S006.data0_11 0 2647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S006.holds0_10 1041 2907 (by decide +kernel)) (Block.ok.part Edge16S102S006.holds0_11 0 2647 (by decide +kernel)))

theorem holds25_75 : Block.ok 16 data25_75 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S006.data0_8 3685 263) (Block.add Edge16S102S006.data0_9 (Block.part Edge16S102S006.data0_10 0 1041)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S006.holds0_8 3685 263 (by decide +kernel)) (Block.ok.add Edge16S102S006.holds0_9 (Block.ok.part Edge16S102S006.holds0_10 0 1041 (by decide +kernel))))

theorem holds25_74 : Block.ok 16 data25_74 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S006.data0_7 2193 1755) (Block.part Edge16S102S006.data0_8 0 3685))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S006.holds0_7 2193 1755 (by decide +kernel)) (Block.ok.part Edge16S102S006.holds0_8 0 3685 (by decide +kernel)))

theorem holds25_73 : Block.ok 16 data25_73 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S006.data0_6 602 3347) (Block.part Edge16S102S006.data0_7 0 2193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S006.holds0_6 602 3347 (by decide +kernel)) (Block.ok.part Edge16S102S006.holds0_7 0 2193 (by decide +kernel)))

theorem holds25_72 : Block.ok 16 data25_72 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S006.data0_4 2991 957) (Block.add Edge16S102S006.data0_5 (Block.part Edge16S102S006.data0_6 0 602)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S006.holds0_4 2991 957 (by decide +kernel)) (Block.ok.add Edge16S102S006.holds0_5 (Block.ok.part Edge16S102S006.holds0_6 0 602 (by decide +kernel))))

theorem holds25_71 : Block.ok 16 data25_71 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S006.data0_3 1561 2387) (Block.part Edge16S102S006.data0_4 0 2991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S006.holds0_3 1561 2387 (by decide +kernel)) (Block.ok.part Edge16S102S006.holds0_4 0 2991 (by decide +kernel)))

theorem holds25_70 : Block.ok 16 data25_70 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S006.data0_1 3940 8) (Block.add Edge16S102S006.data0_2 (Block.part Edge16S102S006.data0_3 0 1561)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S006.holds0_1 3940 8 (by decide +kernel)) (Block.ok.add Edge16S102S006.holds0_2 (Block.ok.part Edge16S102S006.holds0_3 0 1561 (by decide +kernel))))

theorem holds25_69 : Block.ok 16 data25_69 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S006.data0_0 2387 1561) (Block.part Edge16S102S006.data0_1 0 3940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S006.holds0_0 2387 1561 (by decide +kernel)) (Block.ok.part Edge16S102S006.holds0_1 0 3940 (by decide +kernel)))

theorem holds25_68 : Block.ok 16 data25_68 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S005.data0_12 971 2978) (Block.part Edge16S102S006.data0_0 0 2387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S005.holds0_12 971 2978 (by decide +kernel)) (Block.ok.part Edge16S102S006.holds0_0 0 2387 (by decide +kernel)))

theorem holds25_67 : Block.ok 16 data25_67 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S005.data0_10 3374 574) (Block.add Edge16S102S005.data0_11 (Block.part Edge16S102S005.data0_12 0 971)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S005.holds0_10 3374 574 (by decide +kernel)) (Block.ok.add Edge16S102S005.holds0_11 (Block.ok.part Edge16S102S005.holds0_12 0 971 (by decide +kernel))))

theorem holds25_66 : Block.ok 16 data25_66 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S005.data0_9 1881 2067) (Block.part Edge16S102S005.data0_10 0 3374))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S005.holds0_9 1881 2067 (by decide +kernel)) (Block.ok.part Edge16S102S005.holds0_10 0 3374 (by decide +kernel)))

theorem holds25_65 : Block.ok 16 data25_65 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S005.data0_8 137 3811) (Block.part Edge16S102S005.data0_9 0 1881))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S005.holds0_8 137 3811 (by decide +kernel)) (Block.ok.part Edge16S102S005.holds0_9 0 1881 (by decide +kernel)))

theorem holds25_64 : Block.ok 16 data25_64 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S005.data0_6 2711 1238) (Block.add Edge16S102S005.data0_7 (Block.part Edge16S102S005.data0_8 0 137)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S005.holds0_6 2711 1238 (by decide +kernel)) (Block.ok.add Edge16S102S005.holds0_7 (Block.ok.part Edge16S102S005.holds0_8 0 137 (by decide +kernel))))

theorem holds25_63 : Block.ok 16 data25_63 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S005.data0_5 1119 2829) (Block.part Edge16S102S005.data0_6 0 2711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S005.holds0_5 1119 2829 (by decide +kernel)) (Block.ok.part Edge16S102S005.holds0_6 0 2711 (by decide +kernel)))

theorem holds25_62 : Block.ok 16 data25_62 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S005.data0_3 3765 183) (Block.add Edge16S102S005.data0_4 (Block.part Edge16S102S005.data0_5 0 1119)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S005.holds0_3 3765 183 (by decide +kernel)) (Block.ok.add Edge16S102S005.holds0_4 (Block.ok.part Edge16S102S005.holds0_5 0 1119 (by decide +kernel))))

theorem holds25_61 : Block.ok 16 data25_61 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S005.data0_2 2332 1616) (Block.part Edge16S102S005.data0_3 0 3765))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S005.holds0_2 2332 1616 (by decide +kernel)) (Block.ok.part Edge16S102S005.holds0_3 0 3765 (by decide +kernel)))

theorem holds25_60 : Block.ok 16 data25_60 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S005.data0_1 866 3082) (Block.part Edge16S102S005.data0_2 0 2332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S005.holds0_1 866 3082 (by decide +kernel)) (Block.ok.part Edge16S102S005.holds0_2 0 2332 (by decide +kernel)))

theorem holds25_59 : Block.ok 16 data25_59 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S004.data0_12 3325 624) (Block.add Edge16S102S005.data0_0 (Block.part Edge16S102S005.data0_1 0 866)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S004.holds0_12 3325 624 (by decide +kernel)) (Block.ok.add Edge16S102S005.holds0_0 (Block.ok.part Edge16S102S005.holds0_1 0 866 (by decide +kernel))))

theorem holds25_58 : Block.ok 16 data25_58 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S004.data0_11 2248 1700) (Block.part Edge16S102S004.data0_12 0 3325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S004.holds0_11 2248 1700 (by decide +kernel)) (Block.ok.part Edge16S102S004.holds0_12 0 3325 (by decide +kernel)))

theorem holds25_57 : Block.ok 16 data25_57 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S004.data0_10 972 2976) (Block.part Edge16S102S004.data0_11 0 2248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S004.holds0_10 972 2976 (by decide +kernel)) (Block.ok.part Edge16S102S004.holds0_11 0 2248 (by decide +kernel)))

theorem holds25_56 : Block.ok 16 data25_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S004.data0_8 3650 298) (Block.add Edge16S102S004.data0_9 (Block.part Edge16S102S004.data0_10 0 972)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S004.holds0_8 3650 298 (by decide +kernel)) (Block.ok.add Edge16S102S004.holds0_9 (Block.ok.part Edge16S102S004.holds0_10 0 972 (by decide +kernel))))

theorem holds25_55 : Block.ok 16 data25_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S004.data0_7 2761 1187) (Block.part Edge16S102S004.data0_8 0 3650))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S004.holds0_7 2761 1187 (by decide +kernel)) (Block.ok.part Edge16S102S004.holds0_8 0 3650 (by decide +kernel)))

theorem holds25_54 : Block.ok 16 data25_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S004.data0_6 1418 2531) (Block.part Edge16S102S004.data0_7 0 2761))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S004.holds0_6 1418 2531 (by decide +kernel)) (Block.ok.part Edge16S102S004.holds0_7 0 2761 (by decide +kernel)))

theorem holds25_53 : Block.ok 16 data25_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S004.data0_5 435 3513) (Block.part Edge16S102S004.data0_6 0 1418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S004.holds0_5 435 3513 (by decide +kernel)) (Block.ok.part Edge16S102S004.holds0_6 0 1418 (by decide +kernel)))

theorem holds25_52 : Block.ok 16 data25_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S004.data0_3 3383 565) (Block.add Edge16S102S004.data0_4 (Block.part Edge16S102S004.data0_5 0 435)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S004.holds0_3 3383 565 (by decide +kernel)) (Block.ok.add Edge16S102S004.holds0_4 (Block.ok.part Edge16S102S004.holds0_5 0 435 (by decide +kernel))))

theorem holds25_51 : Block.ok 16 data25_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S004.data0_2 2382 1566) (Block.part Edge16S102S004.data0_3 0 3383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S004.holds0_2 2382 1566 (by decide +kernel)) (Block.ok.part Edge16S102S004.holds0_3 0 3383 (by decide +kernel)))

theorem holds25_50 : Block.ok 16 data25_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S004.data0_1 1471 2477) (Block.part Edge16S102S004.data0_2 0 2382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S004.holds0_1 1471 2477 (by decide +kernel)) (Block.ok.part Edge16S102S004.holds0_2 0 2382 (by decide +kernel)))

theorem holds25_49 : Block.ok 16 data25_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S004.data0_0 548 3400) (Block.part Edge16S102S004.data0_1 0 1471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S004.holds0_0 548 3400 (by decide +kernel)) (Block.ok.part Edge16S102S004.holds0_1 0 1471 (by decide +kernel)))

theorem holds25_48 : Block.ok 16 data25_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S003.data0_11 3555 393) (Block.add Edge16S102S003.data0_12 (Block.part Edge16S102S004.data0_0 0 548)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S003.holds0_11 3555 393 (by decide +kernel)) (Block.ok.add Edge16S102S003.holds0_12 (Block.ok.part Edge16S102S004.holds0_0 0 548 (by decide +kernel))))

theorem holds25_47 : Block.ok 16 data25_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S003.data0_10 2680 1268) (Block.part Edge16S102S003.data0_11 0 3555))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S003.holds0_10 2680 1268 (by decide +kernel)) (Block.ok.part Edge16S102S003.holds0_11 0 3555 (by decide +kernel)))

theorem holds25_46 : Block.ok 16 data25_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S003.data0_9 1785 2163) (Block.part Edge16S102S003.data0_10 0 2680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S003.holds0_9 1785 2163 (by decide +kernel)) (Block.ok.part Edge16S102S003.holds0_10 0 2680 (by decide +kernel)))

theorem holds25_45 : Block.ok 16 data25_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S003.data0_8 881 3067) (Block.part Edge16S102S003.data0_9 0 1785))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S003.holds0_8 881 3067 (by decide +kernel)) (Block.ok.part Edge16S102S003.holds0_9 0 1785 (by decide +kernel)))

theorem holds25_44 : Block.ok 16 data25_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S003.data0_6 3834 115) (Block.add Edge16S102S003.data0_7 (Block.part Edge16S102S003.data0_8 0 881)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S003.holds0_6 3834 115 (by decide +kernel)) (Block.ok.add Edge16S102S003.holds0_7 (Block.ok.part Edge16S102S003.holds0_8 0 881 (by decide +kernel))))

theorem holds25_43 : Block.ok 16 data25_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S003.data0_5 3100 848) (Block.part Edge16S102S003.data0_6 0 3834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S003.holds0_5 3100 848 (by decide +kernel)) (Block.ok.part Edge16S102S003.holds0_6 0 3834 (by decide +kernel)))

theorem holds25_42 : Block.ok 16 data25_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S003.data0_4 2324 1624) (Block.part Edge16S102S003.data0_5 0 3100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S003.holds0_4 2324 1624 (by decide +kernel)) (Block.ok.part Edge16S102S003.holds0_5 0 3100 (by decide +kernel)))

theorem holds25_41 : Block.ok 16 data25_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S003.data0_3 1501 2447) (Block.part Edge16S102S003.data0_4 0 2324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S003.holds0_3 1501 2447 (by decide +kernel)) (Block.ok.part Edge16S102S003.holds0_4 0 2324 (by decide +kernel)))

theorem holds25_40 : Block.ok 16 data25_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S003.data0_2 526 3422) (Block.part Edge16S102S003.data0_3 0 1501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S003.holds0_2 526 3422 (by decide +kernel)) (Block.ok.part Edge16S102S003.holds0_3 0 1501 (by decide +kernel)))

theorem holds25_39 : Block.ok 16 data25_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S003.data0_0 3903 45) (Block.add Edge16S102S003.data0_1 (Block.part Edge16S102S003.data0_2 0 526)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S003.holds0_0 3903 45 (by decide +kernel)) (Block.ok.add Edge16S102S003.holds0_1 (Block.ok.part Edge16S102S003.holds0_2 0 526 (by decide +kernel))))

theorem holds25_38 : Block.ok 16 data25_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S002.data0_12 3081 868) (Block.part Edge16S102S003.data0_0 0 3903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S002.holds0_12 3081 868 (by decide +kernel)) (Block.ok.part Edge16S102S003.holds0_0 0 3903 (by decide +kernel)))

theorem holds25_37 : Block.ok 16 data25_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S002.data0_11 2216 1732) (Block.part Edge16S102S002.data0_12 0 3081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S002.holds0_11 2216 1732 (by decide +kernel)) (Block.ok.part Edge16S102S002.holds0_12 0 3081 (by decide +kernel)))

theorem holds25_36 : Block.ok 16 data25_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S102S002.data0_10 1129 2819) (Block.part Edge16S102S002.data0_11 0 2216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S102S002.holds0_10 1129 2819 (by decide +kernel)) (Block.ok.part Edge16S102S002.holds0_11 0 2216 (by decide +kernel)))
