module

public import PeakReview.Proofs.Edge16S021S000.Part00002
public import PeakReview.Proofs.Edge16S021S001.Part00003
public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S021.Data

/-! Terminal root 16. The kernel checks every transition on 166,478 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S021
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds26_30 : Block.ok 16 data26_30 :=
  Block.pass (b := (Block.part Edge16S021S001.data0_9 62 3871)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S021S001.holds0_9 62 3871 (by decide +kernel))

theorem holds26_29 : Block.ok 16 data26_29 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S001.data0_8 141 3792) (Block.part Edge16S021S001.data0_9 0 62))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S001.holds0_8 141 3792 (by decide +kernel)) (Block.ok.part Edge16S021S001.holds0_9 0 62 (by decide +kernel)))

theorem holds26_28 : Block.ok 16 data26_28 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S001.data0_7 394 3539) (Block.part Edge16S021S001.data0_8 0 141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S001.holds0_7 394 3539 (by decide +kernel)) (Block.ok.part Edge16S021S001.holds0_8 0 141 (by decide +kernel)))

theorem holds26_27 : Block.ok 16 data26_27 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S001.data0_6 889 3044) (Block.part Edge16S021S001.data0_7 0 394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S001.holds0_6 889 3044 (by decide +kernel)) (Block.ok.part Edge16S021S001.holds0_7 0 394 (by decide +kernel)))

theorem holds26_26 : Block.ok 16 data26_26 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S001.data0_5 1381 2552) (Block.part Edge16S021S001.data0_6 0 889))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S001.holds0_5 1381 2552 (by decide +kernel)) (Block.ok.part Edge16S021S001.holds0_6 0 889 (by decide +kernel)))

theorem holds26_25 : Block.ok 16 data26_25 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S001.data0_4 2042 1891) (Block.part Edge16S021S001.data0_5 0 1381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S001.holds0_4 2042 1891 (by decide +kernel)) (Block.ok.part Edge16S021S001.holds0_5 0 1381 (by decide +kernel)))

theorem holds26_24 : Block.ok 16 data26_24 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S001.data0_3 2868 1065) (Block.part Edge16S021S001.data0_4 0 2042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S001.holds0_3 2868 1065 (by decide +kernel)) (Block.ok.part Edge16S021S001.holds0_4 0 2042 (by decide +kernel)))

theorem holds26_23 : Block.ok 16 data26_23 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S001.data0_2 3645 288) (Block.part Edge16S021S001.data0_3 0 2868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S001.holds0_2 3645 288 (by decide +kernel)) (Block.ok.part Edge16S021S001.holds0_3 0 2868 (by decide +kernel)))

theorem holds26_22 : Block.ok 16 data26_22 :=
  Block.pass (b := (Block.part Edge16S021S001.data0_2 556 3089)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S021S001.holds0_2 556 3089 (by decide +kernel))

theorem holds26_21 : Block.ok 16 data26_21 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S001.data0_1 1645 2288) (Block.part Edge16S021S001.data0_2 0 556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S001.holds0_1 1645 2288 (by decide +kernel)) (Block.ok.part Edge16S021S001.holds0_2 0 556 (by decide +kernel)))

theorem holds26_20 : Block.ok 16 data26_20 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S001.data0_0 2940 993) (Block.part Edge16S021S001.data0_1 0 1645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S001.holds0_0 2940 993 (by decide +kernel)) (Block.ok.part Edge16S021S001.holds0_1 0 1645 (by decide +kernel)))

theorem holds26_19 : Block.ok 16 data26_19 :=
  Block.pass (b := (Block.part Edge16S021S001.data0_0 326 2614)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S021S001.holds0_0 326 2614 (by decide +kernel))

theorem holds26_18 : Block.ok 16 data26_18 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S000.data0_9 1973 1960) (Block.part Edge16S021S001.data0_0 0 326))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S000.holds0_9 1973 1960 (by decide +kernel)) (Block.ok.part Edge16S021S001.holds0_0 0 326 (by decide +kernel)))

theorem holds26_17 : Block.ok 16 data26_17 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S000.data0_8 3623 310) (Block.part Edge16S021S000.data0_9 0 1973))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S000.holds0_8 3623 310 (by decide +kernel)) (Block.ok.part Edge16S021S000.holds0_9 0 1973 (by decide +kernel)))

theorem holds26_16 : Block.ok 16 data26_16 :=
  Block.pass (b := (Block.part Edge16S021S000.data0_8 741 2882)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S021S000.holds0_8 741 2882 (by decide +kernel))

theorem holds26_15 : Block.ok 16 data26_15 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S000.data0_7 1924 2009) (Block.part Edge16S021S000.data0_8 0 741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S000.holds0_7 1924 2009 (by decide +kernel)) (Block.ok.part Edge16S021S000.holds0_8 0 741 (by decide +kernel)))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S000.data0_6 3169 764) (Block.part Edge16S021S000.data0_7 0 1924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S000.holds0_6 3169 764 (by decide +kernel)) (Block.ok.part Edge16S021S000.holds0_7 0 1924 (by decide +kernel)))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.part Edge16S021S000.data0_6 574 2595)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S021S000.holds0_6 574 2595 (by decide +kernel))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S000.data0_5 2440 1493) (Block.part Edge16S021S000.data0_6 0 574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S000.holds0_5 2440 1493 (by decide +kernel)) (Block.ok.part Edge16S021S000.holds0_6 0 574 (by decide +kernel)))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.part Edge16S021S000.data0_5 600 1840)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S021S000.holds0_5 600 1840 (by decide +kernel))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S000.data0_4 2415 1518) (Block.part Edge16S021S000.data0_5 0 600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S000.holds0_4 2415 1518 (by decide +kernel)) (Block.ok.part Edge16S021S000.holds0_5 0 600 (by decide +kernel)))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.part Edge16S021S000.data0_4 122 2293)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S021S000.holds0_4 122 2293 (by decide +kernel))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S000.data0_3 1732 2201) (Block.part Edge16S021S000.data0_4 0 122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S000.holds0_3 1732 2201 (by decide +kernel)) (Block.ok.part Edge16S021S000.holds0_4 0 122 (by decide +kernel)))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S000.data0_2 3165 768) (Block.part Edge16S021S000.data0_3 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S000.holds0_2 3165 768 (by decide +kernel)) (Block.ok.part Edge16S021S000.holds0_3 0 1732 (by decide +kernel)))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.part Edge16S021S000.data0_2 849 2316)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S021S000.holds0_2 849 2316 (by decide +kernel))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S000.data0_1 2642 1291) (Block.part Edge16S021S000.data0_2 0 849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S000.holds0_1 2642 1291 (by decide +kernel)) (Block.ok.part Edge16S021S000.holds0_2 0 849 (by decide +kernel)))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.part Edge16S021S000.data0_1 1044 1598)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S021S000.holds0_1 1044 1598 (by decide +kernel))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part Edge16S021S000.data0_0 3241 691) (Block.part Edge16S021S000.data0_1 0 1044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part Edge16S021S000.holds0_0 3241 691 (by decide +kernel)) (Block.ok.part Edge16S021S000.holds0_1 0 1044 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.part Edge16S021S000.data0_0 1817 1424)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S021S000.holds0_0 1817 1424 (by decide +kernel))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.part Edge16S021S000.data0_0 805 1012)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S021S000.holds0_0 805 1012 (by decide +kernel))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part Edge16S021S000.data0_0 0 805)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part Edge16S021S000.holds0_0 0 805 (by decide +kernel))

theorem holds25_39 : Block.ok 16 data25_39 :=
  Block.pass (b := (Block.add (Block.part data26_29 3461 488) data26_30)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_29 3461 488 (by decide +kernel)) holds26_30)

theorem holds25_38 : Block.ok 16 data25_38 :=
  Block.pass (b := (Block.add (Block.part data26_28 2799 1150) (Block.part data26_29 0 3461))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_28 2799 1150 (by decide +kernel)) (Block.ok.part holds26_29 0 3461 (by decide +kernel)))

theorem holds25_37 : Block.ok 16 data25_37 :=
  Block.pass (b := (Block.add (Block.part data26_27 2284 1666) (Block.part data26_28 0 2799))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_27 2284 1666 (by decide +kernel)) (Block.ok.part holds26_28 0 2799 (by decide +kernel)))

theorem holds25_36 : Block.ok 16 data25_36 :=
  Block.pass (b := (Block.add (Block.part data26_26 1975 1974) (Block.part data26_27 0 2284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_26 1975 1974 (by decide +kernel)) (Block.ok.part holds26_27 0 2284 (by decide +kernel)))

theorem holds25_35 : Block.ok 16 data25_35 :=
  Block.pass (b := (Block.add (Block.part data26_25 1760 2189) (Block.part data26_26 0 1975))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_25 1760 2189 (by decide +kernel)) (Block.ok.part holds26_26 0 1975 (by decide +kernel)))

theorem holds25_34 : Block.ok 16 data25_34 :=
  Block.pass (b := (Block.add (Block.part data26_24 1726 2224) (Block.part data26_25 0 1760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_24 1726 2224 (by decide +kernel)) (Block.ok.part holds26_25 0 1760 (by decide +kernel)))

theorem holds25_33 : Block.ok 16 data25_33 :=
  Block.pass (b := (Block.add (Block.part data26_23 1790 2159) (Block.part data26_24 0 1726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_23 1790 2159 (by decide +kernel)) (Block.ok.part holds26_24 0 1726 (by decide +kernel)))

theorem holds25_32 : Block.ok 16 data25_32 :=
  Block.pass (b := (Block.add (Block.part data26_22 1925 2024) (Block.part data26_23 0 1790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_22 1925 2024 (by decide +kernel)) (Block.ok.part holds26_23 0 1790 (by decide +kernel)))

theorem holds25_31 : Block.ok 16 data25_31 :=
  Block.pass (b := (Block.add (Block.part data26_21 2397 1552) (Block.part data26_22 0 1925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_21 2397 1552 (by decide +kernel)) (Block.ok.part holds26_22 0 1925 (by decide +kernel)))

theorem holds25_30 : Block.ok 16 data25_30 :=
  Block.pass (b := (Block.add (Block.part data26_20 3039 911) (Block.part data26_21 0 2397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 3039 911 (by decide +kernel)) (Block.ok.part holds26_21 0 2397 (by decide +kernel)))

theorem holds25_29 : Block.ok 16 data25_29 :=
  Block.pass (b := (Block.add (Block.part data26_19 3617 332) (Block.part data26_20 0 3039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 3617 332 (by decide +kernel)) (Block.ok.part holds26_20 0 3039 (by decide +kernel)))
