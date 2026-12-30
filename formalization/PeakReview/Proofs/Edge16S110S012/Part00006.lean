module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S012.Data

/-! Terminal root 16. The kernel checks every transition on 164,441 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S012
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := data16_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds16_0

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := data15_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds15_0

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.part data14_0 1653 2038)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 1653 2038 (by decide +kernel))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.part data14_0 0 1653)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_0 0 1653 (by decide +kernel))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.part data13_1 335 2225)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_1 335 2225 (by decide +kernel))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 1360 1199) (Block.part data13_1 0 335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 1360 1199 (by decide +kernel)) (Block.ok.part holds13_1 0 335 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 1360)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 1360 (by decide +kernel))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.part data12_2 1338 2009)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_2 1338 2009 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_1 2975 371) (Block.part data12_2 0 1338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 2975 371 (by decide +kernel)) (Block.ok.part holds12_2 0 1338 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.part data12_1 1476 1499)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_1 1476 1499 (by decide +kernel))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_0 3332 14) (Block.part data12_1 0 1476))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3332 14 (by decide +kernel)) (Block.ok.part holds12_1 0 1476 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.part data12_0 1921 1411)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 1921 1411 (by decide +kernel))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 1921)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 1921 (by decide +kernel))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.part data11_5 1787 1982)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_5 1787 1982 (by decide +kernel))

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_4 3558 211) (Block.part data11_5 0 1787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 3558 211 (by decide +kernel)) (Block.ok.part holds11_5 0 1787 (by decide +kernel)))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.part data11_4 1824 1734)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 1824 1734 (by decide +kernel))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.part data11_4 312 1512)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_4 312 1512 (by decide +kernel))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_3 2599 1170) (Block.part data11_4 0 312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 2599 1170 (by decide +kernel)) (Block.ok.part holds11_4 0 312 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.part data11_3 603 1996)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_3 603 1996 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_2 2295 1474) (Block.part data11_3 0 603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2295 1474 (by decide +kernel)) (Block.ok.part holds11_3 0 603 (by decide +kernel)))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.part data11_2 253 2042)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_2 253 2042 (by decide +kernel))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_1 2197 1572) (Block.part data11_2 0 253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 2197 1572 (by decide +kernel)) (Block.ok.part holds11_2 0 253 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_1 373 1824)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_1 373 1824 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_0 2068 1700) (Block.part data11_1 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_0 2068 1700 (by decide +kernel)) (Block.ok.part holds11_1 0 373 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 2068)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 2068 (by decide +kernel))

theorem holds9_24 : Block.ok 16 data9_24 :=
  Block.pass (b := (Block.part data10_11 2311 1682)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 2311 1682 (by decide +kernel))

theorem holds9_23 : Block.ok 16 data9_23 :=
  Block.pass (b := (Block.part data10_11 378 1933)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_11 378 1933 (by decide +kernel))

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.add (Block.part data10_10 2549 1443) (Block.part data10_11 0 378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2549 1443 (by decide +kernel)) (Block.ok.part holds10_11 0 378 (by decide +kernel)))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.part data10_10 744 1805)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_10 744 1805 (by decide +kernel))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.add (Block.part data10_9 2981 1011) (Block.part data10_10 0 744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 2981 1011 (by decide +kernel)) (Block.ok.part holds10_10 0 744 (by decide +kernel)))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.part data10_9 1126 1855)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 1126 1855 (by decide +kernel))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_8 3304 688) (Block.part data10_9 0 1126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3304 688 (by decide +kernel)) (Block.ok.part holds10_9 0 1126 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_8 1444 1860)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 1444 1860 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_7 3687 306) (Block.part data10_8 0 1444))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3687 306 (by decide +kernel)) (Block.ok.part holds10_8 0 1444 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.part data10_7 1844 1843)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 1844 1843 (by decide +kernel))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_6 3896 96) (Block.part data10_7 0 1844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3896 96 (by decide +kernel)) (Block.ok.part holds10_7 0 1844 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.part data10_6 1938 1958)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 1938 1958 (by decide +kernel))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_6 55 1883)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 55 1883 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_5 1925 2067) (Block.part data10_6 0 55))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1925 2067 (by decide +kernel)) (Block.ok.part holds10_6 0 55 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_4 3667 325) (Block.part data10_5 0 1925))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3667 325 (by decide +kernel)) (Block.ok.part holds10_5 0 1925 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_4 1529 2138)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 1529 2138 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_3 3377 616) (Block.part data10_4 0 1529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3377 616 (by decide +kernel)) (Block.ok.part holds10_4 0 1529 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_3 1403 1974)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 1403 1974 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_2 3653 339) (Block.part data10_3 0 1403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3653 339 (by decide +kernel)) (Block.ok.part holds10_3 0 1403 (by decide +kernel)))
