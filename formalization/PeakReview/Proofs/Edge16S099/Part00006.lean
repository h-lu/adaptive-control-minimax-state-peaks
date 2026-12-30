module

public import PeakReview.Proofs.Edge16S099S000.Part00001
public import PeakReview.Proofs.Edge16S099S001.Part00002
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S099.Data

/-! Terminal root 16. The kernel checks every transition on 167,149 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S099
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds29_23 : Block.ok 16 data29_23 :=
  Block.pass (b := (Block.part Edge16S099S001.data0_6 1174 2690)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S099S001.holds0_6 1174 2690 (by decide +kernel))

theorem holds29_22 : Block.ok 16 data29_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S001.data0_5 2402 1461) (Block.part Edge16S099S001.data0_6 0 1174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S001.holds0_5 2402 1461 (by decide +kernel)) (Block.ok.part Edge16S099S001.holds0_6 0 1174 (by decide +kernel)))

theorem holds29_21 : Block.ok 16 data29_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S001.data0_4 3769 94) (Block.part Edge16S099S001.data0_5 0 2402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S001.holds0_4 3769 94 (by decide +kernel)) (Block.ok.part Edge16S099S001.holds0_5 0 2402 (by decide +kernel)))

theorem holds29_20 : Block.ok 16 data29_20 :=
  Block.pass (b := (Block.part Edge16S099S001.data0_4 1338 2431)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S099S001.holds0_4 1338 2431 (by decide +kernel))

theorem holds29_19 : Block.ok 16 data29_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S001.data0_3 2977 887) (Block.part Edge16S099S001.data0_4 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S001.holds0_3 2977 887 (by decide +kernel)) (Block.ok.part Edge16S099S001.holds0_4 0 1338 (by decide +kernel)))

theorem holds29_18 : Block.ok 16 data29_18 :=
  Block.pass (b := (Block.part Edge16S099S001.data0_3 595 2382)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S099S001.holds0_3 595 2382 (by decide +kernel))

theorem holds29_17 : Block.ok 16 data29_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S001.data0_2 2281 1582) (Block.part Edge16S099S001.data0_3 0 595))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S001.holds0_2 2281 1582 (by decide +kernel)) (Block.ok.part Edge16S099S001.holds0_3 0 595 (by decide +kernel)))

theorem holds29_16 : Block.ok 16 data29_16 :=
  Block.pass (b := (Block.part Edge16S099S001.data0_2 168 2113)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S099S001.holds0_2 168 2113 (by decide +kernel))

theorem holds29_15 : Block.ok 16 data29_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S001.data0_1 1927 1936) (Block.part Edge16S099S001.data0_2 0 168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S001.holds0_1 1927 1936 (by decide +kernel)) (Block.ok.part Edge16S099S001.holds0_2 0 168 (by decide +kernel)))

theorem holds29_14 : Block.ok 16 data29_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S001.data0_0 3512 351) (Block.part Edge16S099S001.data0_1 0 1927))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S001.holds0_0 3512 351 (by decide +kernel)) (Block.ok.part Edge16S099S001.holds0_1 0 1927 (by decide +kernel)))

theorem holds29_13 : Block.ok 16 data29_13 :=
  Block.pass (b := (Block.part Edge16S099S001.data0_0 1092 2420)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S099S001.holds0_0 1092 2420 (by decide +kernel))

theorem holds29_12 : Block.ok 16 data29_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S000.data0_6 2300 1564) (Block.part Edge16S099S001.data0_0 0 1092))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S000.holds0_6 2300 1564 (by decide +kernel)) (Block.ok.part Edge16S099S001.holds0_0 0 1092 (by decide +kernel)))

theorem holds29_11 : Block.ok 16 data29_11 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S000.data0_5 3681 182) (Block.part Edge16S099S000.data0_6 0 2300))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S000.holds0_5 3681 182 (by decide +kernel)) (Block.ok.part Edge16S099S000.holds0_6 0 2300 (by decide +kernel)))

theorem holds29_10 : Block.ok 16 data29_10 :=
  Block.pass (b := (Block.part Edge16S099S000.data0_5 1592 2089)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S099S000.holds0_5 1592 2089 (by decide +kernel))

theorem holds29_9 : Block.ok 16 data29_9 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S000.data0_4 3460 403) (Block.part Edge16S099S000.data0_5 0 1592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S000.holds0_4 3460 403 (by decide +kernel)) (Block.ok.part Edge16S099S000.holds0_5 0 1592 (by decide +kernel)))

theorem holds29_8 : Block.ok 16 data29_8 :=
  Block.pass (b := (Block.part Edge16S099S000.data0_4 1554 1906)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S099S000.holds0_4 1554 1906 (by decide +kernel))

theorem holds29_7 : Block.ok 16 data29_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S000.data0_3 3386 478) (Block.part Edge16S099S000.data0_4 0 1554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S000.holds0_3 3386 478 (by decide +kernel)) (Block.ok.part Edge16S099S000.holds0_4 0 1554 (by decide +kernel)))

theorem holds29_6 : Block.ok 16 data29_6 :=
  Block.pass (b := (Block.part Edge16S099S000.data0_3 1382 2004)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S099S000.holds0_3 1382 2004 (by decide +kernel))

theorem holds29_5 : Block.ok 16 data29_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S000.data0_2 3067 796) (Block.part Edge16S099S000.data0_3 0 1382))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S000.holds0_2 3067 796 (by decide +kernel)) (Block.ok.part Edge16S099S000.holds0_3 0 1382 (by decide +kernel)))

theorem holds29_4 : Block.ok 16 data29_4 :=
  Block.pass (b := (Block.part Edge16S099S000.data0_2 668 2399)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S099S000.holds0_2 668 2399 (by decide +kernel))

theorem holds29_3 : Block.ok 16 data29_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S000.data0_1 2382 1481) (Block.part Edge16S099S000.data0_2 0 668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S000.holds0_1 2382 1481 (by decide +kernel)) (Block.ok.part Edge16S099S000.holds0_2 0 668 (by decide +kernel)))

theorem holds29_2 : Block.ok 16 data29_2 :=
  Block.pass (b := (Block.part Edge16S099S000.data0_1 337 2045)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S099S000.holds0_1 337 2045 (by decide +kernel))

theorem holds29_1 : Block.ok 16 data29_1 :=
  Block.pass (b := (Block.add (Block.part Edge16S099S000.data0_0 1830 2033) (Block.part Edge16S099S000.data0_1 0 337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S099S000.holds0_0 1830 2033 (by decide +kernel)) (Block.ok.part Edge16S099S000.holds0_1 0 337 (by decide +kernel)))

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := (Block.part Edge16S099S000.data0_0 0 1830)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S099S000.holds0_0 0 1830 (by decide +kernel))

theorem holds28_32 : Block.ok 16 data28_32 :=
  Block.pass (b := (Block.part data29_23 1175 2768)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_23 1175 2768 (by decide +kernel))

theorem holds28_31 : Block.ok 16 data28_31 :=
  Block.pass (b := (Block.add (Block.part data29_22 2004 1938) (Block.part data29_23 0 1175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_22 2004 1938 (by decide +kernel)) (Block.ok.part holds29_23 0 1175 (by decide +kernel)))

theorem holds28_30 : Block.ok 16 data28_30 :=
  Block.pass (b := (Block.add (Block.part data29_21 2763 1179) (Block.part data29_22 0 2004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_21 2763 1179 (by decide +kernel)) (Block.ok.part holds29_22 0 2004 (by decide +kernel)))

theorem holds28_29 : Block.ok 16 data28_29 :=
  Block.pass (b := (Block.add (Block.part data29_20 3536 406) (Block.part data29_21 0 2763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_20 3536 406 (by decide +kernel)) (Block.ok.part holds29_21 0 2763 (by decide +kernel)))

theorem holds28_28 : Block.ok 16 data28_28 :=
  Block.pass (b := (Block.part data29_20 375 3161)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_20 375 3161 (by decide +kernel))

theorem holds28_27 : Block.ok 16 data28_27 :=
  Block.pass (b := (Block.add (Block.part data29_19 1208 2734) (Block.part data29_20 0 375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_19 1208 2734 (by decide +kernel)) (Block.ok.part holds29_20 0 375 (by decide +kernel)))

theorem holds28_26 : Block.ok 16 data28_26 :=
  Block.pass (b := (Block.add (Block.part data29_18 2130 1812) (Block.part data29_19 0 1208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_18 2130 1812 (by decide +kernel)) (Block.ok.part holds29_19 0 1208 (by decide +kernel)))

theorem holds28_25 : Block.ok 16 data28_25 :=
  Block.pass (b := (Block.add (Block.part data29_17 2975 967) (Block.part data29_18 0 2130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_17 2975 967 (by decide +kernel)) (Block.ok.part holds29_18 0 2130 (by decide +kernel)))

theorem holds28_24 : Block.ok 16 data28_24 :=
  Block.pass (b := (Block.add (Block.part data29_16 3933 9) (Block.part data29_17 0 2975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_16 3933 9 (by decide +kernel)) (Block.ok.part holds29_17 0 2975 (by decide +kernel)))

theorem holds28_23 : Block.ok 16 data28_23 :=
  Block.pass (b := (Block.part data29_16 1014 2919)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_16 1014 2919 (by decide +kernel))

theorem holds28_22 : Block.ok 16 data28_22 :=
  Block.pass (b := (Block.add (Block.part data29_15 2073 1870) (Block.part data29_16 0 1014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_15 2073 1870 (by decide +kernel)) (Block.ok.part holds29_16 0 1014 (by decide +kernel)))

theorem holds28_21 : Block.ok 16 data28_21 :=
  Block.pass (b := (Block.add (Block.part data29_14 3236 706) (Block.part data29_15 0 2073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_14 3236 706 (by decide +kernel)) (Block.ok.part holds29_15 0 2073 (by decide +kernel)))

theorem holds28_20 : Block.ok 16 data28_20 :=
  Block.pass (b := (Block.part data29_14 541 2695)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_14 541 2695 (by decide +kernel))

theorem holds28_19 : Block.ok 16 data28_19 :=
  Block.pass (b := (Block.add (Block.part data29_13 1857 2085) (Block.part data29_14 0 541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_13 1857 2085 (by decide +kernel)) (Block.ok.part holds29_14 0 541 (by decide +kernel)))

theorem holds28_18 : Block.ok 16 data28_18 :=
  Block.pass (b := (Block.add (Block.part data29_12 3119 823) (Block.part data29_13 0 1857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_12 3119 823 (by decide +kernel)) (Block.ok.part holds29_13 0 1857 (by decide +kernel)))

theorem holds28_17 : Block.ok 16 data28_17 :=
  Block.pass (b := (Block.part data29_12 380 2739)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_12 380 2739 (by decide +kernel))

theorem holds28_16 : Block.ok 16 data28_16 :=
  Block.pass (b := (Block.add (Block.part data29_11 1533 2409) (Block.part data29_12 0 380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_11 1533 2409 (by decide +kernel)) (Block.ok.part holds29_12 0 380 (by decide +kernel)))

theorem holds28_15 : Block.ok 16 data28_15 :=
  Block.pass (b := (Block.add (Block.part data29_10 2552 1390) (Block.part data29_11 0 1533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_10 2552 1390 (by decide +kernel)) (Block.ok.part holds29_11 0 1533 (by decide +kernel)))
