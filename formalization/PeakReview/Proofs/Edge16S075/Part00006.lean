module

public import PeakReview.Proofs.Edge16S075S000.Part00005
public import PeakReview.Proofs.Edge16S075S001.Part00005
public import PeakReview.Proofs.Edge16S075S002.Part00007
public import PeakReview.Proofs.Edge16S075S003.Part00008
public import PeakReview.Proofs.Edge16S075S004.Part00008
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S075.Data

/-! Terminal root 16. The kernel checks every transition on 168,969 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds23_56 : Block.ok 16 data23_56 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S004.data0_10 3072 681) Edge16S075S004.data0_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S004.holds0_10 3072 681 (by decide +kernel)) Edge16S075S004.holds0_11)

theorem holds23_55 : Block.ok 16 data23_55 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S004.data0_9 2543 1210) (Block.part Edge16S075S004.data0_10 0 3072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S004.holds0_9 2543 1210 (by decide +kernel)) (Block.ok.part Edge16S075S004.holds0_10 0 3072 (by decide +kernel)))

theorem holds23_54 : Block.ok 16 data23_54 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S004.data0_8 1859 1894) (Block.part Edge16S075S004.data0_9 0 2543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S004.holds0_8 1859 1894 (by decide +kernel)) (Block.ok.part Edge16S075S004.holds0_9 0 2543 (by decide +kernel)))

theorem holds23_53 : Block.ok 16 data23_53 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S004.data0_7 1264 2489) (Block.part Edge16S075S004.data0_8 0 1859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S004.holds0_7 1264 2489 (by decide +kernel)) (Block.ok.part Edge16S075S004.holds0_8 0 1859 (by decide +kernel)))

theorem holds23_52 : Block.ok 16 data23_52 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S004.data0_6 906 2847) (Block.part Edge16S075S004.data0_7 0 1264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S004.holds0_6 906 2847 (by decide +kernel)) (Block.ok.part Edge16S075S004.holds0_7 0 1264 (by decide +kernel)))

theorem holds23_51 : Block.ok 16 data23_51 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S004.data0_5 474 3279) (Block.part Edge16S075S004.data0_6 0 906))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S004.holds0_5 474 3279 (by decide +kernel)) (Block.ok.part Edge16S075S004.holds0_6 0 906 (by decide +kernel)))

theorem holds23_50 : Block.ok 16 data23_50 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S004.data0_4 59 3694) (Block.part Edge16S075S004.data0_5 0 474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S004.holds0_4 59 3694 (by decide +kernel)) (Block.ok.part Edge16S075S004.holds0_5 0 474 (by decide +kernel)))

theorem holds23_49 : Block.ok 16 data23_49 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S004.data0_2 3408 345) (Block.add Edge16S075S004.data0_3 (Block.part Edge16S075S004.data0_4 0 59)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S004.holds0_2 3408 345 (by decide +kernel)) (Block.ok.add Edge16S075S004.holds0_3 (Block.ok.part Edge16S075S004.holds0_4 0 59 (by decide +kernel))))

theorem holds23_48 : Block.ok 16 data23_48 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S004.data0_1 2904 849) (Block.part Edge16S075S004.data0_2 0 3408))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S004.holds0_1 2904 849 (by decide +kernel)) (Block.ok.part Edge16S075S004.holds0_2 0 3408 (by decide +kernel)))

theorem holds23_47 : Block.ok 16 data23_47 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S004.data0_0 2430 1323) (Block.part Edge16S075S004.data0_1 0 2904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S004.holds0_0 2430 1323 (by decide +kernel)) (Block.ok.part Edge16S075S004.holds0_1 0 2904 (by decide +kernel)))

theorem holds23_46 : Block.ok 16 data23_46 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S003.data0_11 2016 1738) (Block.part Edge16S075S004.data0_0 0 2430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S003.holds0_11 2016 1738 (by decide +kernel)) (Block.ok.part Edge16S075S004.holds0_0 0 2430 (by decide +kernel)))

theorem holds23_45 : Block.ok 16 data23_45 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S003.data0_10 1739 2014) (Block.part Edge16S075S003.data0_11 0 2016))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S003.holds0_10 1739 2014 (by decide +kernel)) (Block.ok.part Edge16S075S003.holds0_11 0 2016 (by decide +kernel)))

theorem holds23_44 : Block.ok 16 data23_44 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S003.data0_9 1445 2308) (Block.part Edge16S075S003.data0_10 0 1739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S003.holds0_9 1445 2308 (by decide +kernel)) (Block.ok.part Edge16S075S003.holds0_10 0 1739 (by decide +kernel)))

theorem holds23_43 : Block.ok 16 data23_43 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S003.data0_8 1000 2753) (Block.part Edge16S075S003.data0_9 0 1445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S003.holds0_8 1000 2753 (by decide +kernel)) (Block.ok.part Edge16S075S003.holds0_9 0 1445 (by decide +kernel)))

theorem holds23_42 : Block.ok 16 data23_42 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S003.data0_7 332 3421) (Block.part Edge16S075S003.data0_8 0 1000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S003.holds0_7 332 3421 (by decide +kernel)) (Block.ok.part Edge16S075S003.holds0_8 0 1000 (by decide +kernel)))

theorem holds23_41 : Block.ok 16 data23_41 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S003.data0_5 3722 31) (Block.add Edge16S075S003.data0_6 (Block.part Edge16S075S003.data0_7 0 332)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S003.holds0_5 3722 31 (by decide +kernel)) (Block.ok.add Edge16S075S003.holds0_6 (Block.ok.part Edge16S075S003.holds0_7 0 332 (by decide +kernel))))

theorem holds23_40 : Block.ok 16 data23_40 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S003.data0_4 3438 315) (Block.part Edge16S075S003.data0_5 0 3722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S003.holds0_4 3438 315 (by decide +kernel)) (Block.ok.part Edge16S075S003.holds0_5 0 3722 (by decide +kernel)))

theorem holds23_39 : Block.ok 16 data23_39 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S003.data0_3 3231 522) (Block.part Edge16S075S003.data0_4 0 3438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S003.holds0_3 3231 522 (by decide +kernel)) (Block.ok.part Edge16S075S003.holds0_4 0 3438 (by decide +kernel)))

theorem holds23_38 : Block.ok 16 data23_38 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S003.data0_2 2968 785) (Block.part Edge16S075S003.data0_3 0 3231))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S003.holds0_2 2968 785 (by decide +kernel)) (Block.ok.part Edge16S075S003.holds0_3 0 3231 (by decide +kernel)))

theorem holds23_37 : Block.ok 16 data23_37 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S003.data0_1 2831 922) (Block.part Edge16S075S003.data0_2 0 2968))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S003.holds0_1 2831 922 (by decide +kernel)) (Block.ok.part Edge16S075S003.holds0_2 0 2968 (by decide +kernel)))

theorem holds23_36 : Block.ok 16 data23_36 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S003.data0_0 2416 1337) (Block.part Edge16S075S003.data0_1 0 2831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S003.holds0_0 2416 1337 (by decide +kernel)) (Block.ok.part Edge16S075S003.holds0_1 0 2831 (by decide +kernel)))

theorem holds23_35 : Block.ok 16 data23_35 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S002.data0_11 1820 1934) (Block.part Edge16S075S003.data0_0 0 2416))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S002.holds0_11 1820 1934 (by decide +kernel)) (Block.ok.part Edge16S075S003.holds0_0 0 2416 (by decide +kernel)))

theorem holds23_34 : Block.ok 16 data23_34 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S002.data0_10 1404 2349) (Block.part Edge16S075S002.data0_11 0 1820))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S002.holds0_10 1404 2349 (by decide +kernel)) (Block.ok.part Edge16S075S002.holds0_11 0 1820 (by decide +kernel)))

theorem holds23_33 : Block.ok 16 data23_33 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S002.data0_9 922 2831) (Block.part Edge16S075S002.data0_10 0 1404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S002.holds0_9 922 2831 (by decide +kernel)) (Block.ok.part Edge16S075S002.holds0_10 0 1404 (by decide +kernel)))

theorem holds23_32 : Block.ok 16 data23_32 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S002.data0_8 451 3302) (Block.part Edge16S075S002.data0_9 0 922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S002.holds0_8 451 3302 (by decide +kernel)) (Block.ok.part Edge16S075S002.holds0_9 0 922 (by decide +kernel)))

theorem holds23_31 : Block.ok 16 data23_31 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S002.data0_7 77 3676) (Block.part Edge16S075S002.data0_8 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S002.holds0_7 77 3676 (by decide +kernel)) (Block.ok.part Edge16S075S002.holds0_8 0 451 (by decide +kernel)))

theorem holds23_30 : Block.ok 16 data23_30 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S002.data0_5 3527 226) (Block.add Edge16S075S002.data0_6 (Block.part Edge16S075S002.data0_7 0 77)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S002.holds0_5 3527 226 (by decide +kernel)) (Block.ok.add Edge16S075S002.holds0_6 (Block.ok.part Edge16S075S002.holds0_7 0 77 (by decide +kernel))))

theorem holds23_29 : Block.ok 16 data23_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S002.data0_4 3222 531) (Block.part Edge16S075S002.data0_5 0 3527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S002.holds0_4 3222 531 (by decide +kernel)) (Block.ok.part Edge16S075S002.holds0_5 0 3527 (by decide +kernel)))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S002.data0_3 2942 811) (Block.part Edge16S075S002.data0_4 0 3222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S002.holds0_3 2942 811 (by decide +kernel)) (Block.ok.part Edge16S075S002.holds0_4 0 3222 (by decide +kernel)))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S002.data0_2 2707 1046) (Block.part Edge16S075S002.data0_3 0 2942))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S002.holds0_2 2707 1046 (by decide +kernel)) (Block.ok.part Edge16S075S002.holds0_3 0 2942 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S002.data0_1 2420 1333) (Block.part Edge16S075S002.data0_2 0 2707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S002.holds0_1 2420 1333 (by decide +kernel)) (Block.ok.part Edge16S075S002.holds0_2 0 2707 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S002.data0_0 2212 1541) (Block.part Edge16S075S002.data0_1 0 2420))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S002.holds0_0 2212 1541 (by decide +kernel)) (Block.ok.part Edge16S075S002.holds0_1 0 2420 (by decide +kernel)))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S001.data0_11 1917 1837) (Block.part Edge16S075S002.data0_0 0 2212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S001.holds0_11 1917 1837 (by decide +kernel)) (Block.ok.part Edge16S075S002.holds0_0 0 2212 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S001.data0_10 1691 2062) (Block.part Edge16S075S001.data0_11 0 1917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S001.holds0_10 1691 2062 (by decide +kernel)) (Block.ok.part Edge16S075S001.holds0_11 0 1917 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S001.data0_9 1459 2294) (Block.part Edge16S075S001.data0_10 0 1691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S001.holds0_9 1459 2294 (by decide +kernel)) (Block.ok.part Edge16S075S001.holds0_10 0 1691 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S001.data0_8 1278 2475) (Block.part Edge16S075S001.data0_9 0 1459))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S001.holds0_8 1278 2475 (by decide +kernel)) (Block.ok.part Edge16S075S001.holds0_9 0 1459 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S001.data0_7 1237 2516) (Block.part Edge16S075S001.data0_8 0 1278))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S001.holds0_7 1237 2516 (by decide +kernel)) (Block.ok.part Edge16S075S001.holds0_8 0 1278 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S001.data0_6 1381 2372) (Block.part Edge16S075S001.data0_7 0 1237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S001.holds0_6 1381 2372 (by decide +kernel)) (Block.ok.part Edge16S075S001.holds0_7 0 1237 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S001.data0_5 1370 2383) (Block.part Edge16S075S001.data0_6 0 1381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S001.holds0_5 1370 2383 (by decide +kernel)) (Block.ok.part Edge16S075S001.holds0_6 0 1381 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S001.data0_4 1429 2324) (Block.part Edge16S075S001.data0_5 0 1370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S001.holds0_4 1429 2324 (by decide +kernel)) (Block.ok.part Edge16S075S001.holds0_5 0 1370 (by decide +kernel)))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S001.data0_3 1544 2209) (Block.part Edge16S075S001.data0_4 0 1429))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S001.holds0_3 1544 2209 (by decide +kernel)) (Block.ok.part Edge16S075S001.holds0_4 0 1429 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S075S001.data0_2 1588 2165) (Block.part Edge16S075S001.data0_3 0 1544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S075S001.holds0_2 1588 2165 (by decide +kernel)) (Block.ok.part Edge16S075S001.holds0_3 0 1544 (by decide +kernel)))
