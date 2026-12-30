module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S106S007.Data

/-! Terminal root 16. The kernel checks every transition on 161,785 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_0 2096 1088)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 2096 1088 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1028 1068)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1028 1068 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1028)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1028 (by decide +kernel))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_2 1158 1620)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 1158 1620 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 2208 570) (Block.part data6_2 0 1158))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2208 570 (by decide +kernel)) (Block.ok.part holds6_2 0 1158 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 529 1679)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 529 1679 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1672 1106) (Block.part data6_1 0 529))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1672 1106 (by decide +kernel)) (Block.ok.part holds6_1 0 529 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1672)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1672 (by decide +kernel))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.part data5_4 2415 1605)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 2415 1605 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.part data5_4 552 1863)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 552 1863 (by decide +kernel))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_3 2594 1425) (Block.part data5_4 0 552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2594 1425 (by decide +kernel)) (Block.ok.part holds5_4 0 552 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_3 588 2006)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 588 2006 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_2 2525 1495) (Block.part data5_3 0 588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2525 1495 (by decide +kernel)) (Block.ok.part holds5_3 0 588 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_2 515 2010)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 515 2010 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 2349 1670) (Block.part data5_2 0 515))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2349 1670 (by decide +kernel)) (Block.ok.part holds5_2 0 515 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 248 2101)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 248 2101 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 1988 2031) (Block.part data5_1 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 1988 2031 (by decide +kernel)) (Block.ok.part holds5_1 0 248 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 1988)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 1988 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.part data4_9 1488 2269)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_9 1488 2269 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_8 2898 859) (Block.part data4_9 0 1488))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2898 859 (by decide +kernel)) (Block.ok.part holds4_9 0 1488 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.part data4_8 564 2334)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_8 564 2334 (by decide +kernel))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_7 1901 1855) (Block.part data4_8 0 564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 1901 1855 (by decide +kernel)) (Block.ok.part holds4_8 0 564 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_6 3108 649) (Block.part data4_7 0 1901))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3108 649 (by decide +kernel)) (Block.ok.part holds4_7 0 1901 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.part data4_6 404 2704)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_6 404 2704 (by decide +kernel))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_5 1454 2302) (Block.part data4_6 0 404))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1454 2302 (by decide +kernel)) (Block.ok.part holds4_6 0 404 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_4 2577 1180) (Block.part data4_5 0 1454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2577 1180 (by decide +kernel)) (Block.ok.part holds4_5 0 1454 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_3 3723 34) (Block.part data4_4 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3723 34 (by decide +kernel)) (Block.ok.part holds4_4 0 2577 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_3 1161 2562)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 1161 2562 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 2343 1413) (Block.part data4_3 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2343 1413 (by decide +kernel)) (Block.ok.part holds4_3 0 1161 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 3697 60) (Block.part data4_2 0 2343))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3697 60 (by decide +kernel)) (Block.ok.part holds4_2 0 2343 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 1222 2475)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1222 2475 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2514 1242) (Block.part data4_1 0 1222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2514 1242 (by decide +kernel)) (Block.ok.part holds4_1 0 1222 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2514)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2514 (by decide +kernel))

theorem holds2_17 : Block.ok 16 data2_17 :=
  Block.pass (b := (Block.part data3_14 399 3596)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_14 399 3596 (by decide +kernel))

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.add (Block.part data3_13 810 3185) (Block.part data3_14 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 810 3185 (by decide +kernel)) (Block.ok.part holds3_14 0 399 (by decide +kernel)))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_12 1275 2720) (Block.part data3_13 0 810))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 1275 2720 (by decide +kernel)) (Block.ok.part holds3_13 0 810 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_11 1781 2214) (Block.part data3_12 0 1275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 1781 2214 (by decide +kernel)) (Block.ok.part holds3_12 0 1275 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_10 2363 1632) (Block.part data3_11 0 1781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 2363 1632 (by decide +kernel)) (Block.ok.part holds3_11 0 1781 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_9 2939 1056) (Block.part data3_10 0 2363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2939 1056 (by decide +kernel)) (Block.ok.part holds3_10 0 2363 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_8 3483 512) (Block.part data3_9 0 2939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3483 512 (by decide +kernel)) (Block.ok.part holds3_9 0 2939 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.part data3_8 42 3441)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_8 42 3441 (by decide +kernel))
