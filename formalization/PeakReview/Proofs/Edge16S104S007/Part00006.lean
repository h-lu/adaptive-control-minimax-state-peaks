module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S104S007.Data

/-! Terminal root 16. The kernel checks every transition on 164,845 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S007
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := data14_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds14_0

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := data13_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds13_0

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.part data11_0 2870 1089)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 2870 1089 (by decide +kernel))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.part data11_0 1975 895)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1975 895 (by decide +kernel))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.part data11_0 1278 697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 1278 697 (by decide +kernel))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.part data11_0 0 1278)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_0 0 1278 (by decide +kernel))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.part data10_3 2151 1664)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 2151 1664 (by decide +kernel))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_3 373 1778)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_3 373 1778 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_2 2534 1281) (Block.part data10_3 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2534 1281 (by decide +kernel)) (Block.ok.part holds10_3 0 373 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_2 995 1539)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 995 1539 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_1 3407 408) (Block.part data10_2 0 995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3407 408 (by decide +kernel)) (Block.ok.part holds10_2 0 995 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.part data10_1 2206 1201)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 2206 1201 (by decide +kernel))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_1 1282 924)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 1282 924 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_1 398 884)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 398 884 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_0 2896 919) (Block.part data10_1 0 398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2896 919 (by decide +kernel)) (Block.ok.part holds10_1 0 398 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.part data10_0 1454 1442)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 1454 1442 (by decide +kernel))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 1454)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 1454 (by decide +kernel))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.part data9_10 1075 2822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 1075 2822 (by decide +kernel))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_9 2410 1487) (Block.part data9_10 0 1075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 2410 1487 (by decide +kernel)) (Block.ok.part holds9_10 0 1075 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_8 3801 96) (Block.part data9_9 0 2410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3801 96 (by decide +kernel)) (Block.ok.part holds9_9 0 2410 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.part data9_8 1275 2526)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_8 1275 2526 (by decide +kernel))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_7 2629 1268) (Block.part data9_8 0 1275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2629 1268 (by decide +kernel)) (Block.ok.part holds9_8 0 1275 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_7 233 2396)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 233 2396 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_6 1677 2220) (Block.part data9_7 0 233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1677 2220 (by decide +kernel)) (Block.ok.part holds9_7 0 233 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_5 3261 636) (Block.part data9_6 0 1677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 3261 636 (by decide +kernel)) (Block.ok.part holds9_6 0 1677 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_5 1266 1995)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_5 1266 1995 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_4 3130 767) (Block.part data9_5 0 1266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3130 767 (by decide +kernel)) (Block.ok.part holds9_5 0 1266 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.part data9_4 1141 1989)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_4 1141 1989 (by decide +kernel))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_3 3040 857) (Block.part data9_4 0 1141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 3040 857 (by decide +kernel)) (Block.ok.part holds9_4 0 1141 (by decide +kernel)))

theorem holds8_6 : Block.ok 16 data8_6 :=
  Block.pass (b := (Block.part data9_3 949 2091)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_3 949 2091 (by decide +kernel))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_2 2780 1117) (Block.part data9_3 0 949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2780 1117 (by decide +kernel)) (Block.ok.part holds9_3 0 949 (by decide +kernel)))

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.part data9_2 707 2073)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_2 707 2073 (by decide +kernel))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_1 2470 1427) (Block.part data9_2 0 707))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 2470 1427 (by decide +kernel)) (Block.ok.part holds9_2 0 707 (by decide +kernel)))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.part data9_1 269 2201)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_1 269 2201 (by decide +kernel))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_0 1959 1937) (Block.part data9_1 0 269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_0 1959 1937 (by decide +kernel)) (Block.ok.part holds9_1 0 269 (by decide +kernel)))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.part data9_0 0 1959)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_0 0 1959 (by decide +kernel))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.part data8_18 438 3484)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_18 438 3484 (by decide +kernel))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_17 1056 2866) (Block.part data8_18 0 438))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 1056 2866 (by decide +kernel)) (Block.ok.part holds8_18 0 438 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_16 1757 2165) (Block.part data8_17 0 1056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 1757 2165 (by decide +kernel)) (Block.ok.part holds8_17 0 1056 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_15 2339 1583) (Block.part data8_16 0 1757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2339 1583 (by decide +kernel)) (Block.ok.part holds8_16 0 1757 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.add (Block.part data8_14 2867 1055) (Block.part data8_15 0 2339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2867 1055 (by decide +kernel)) (Block.ok.part holds8_15 0 2339 (by decide +kernel)))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_13 3457 465) (Block.part data8_14 0 2867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 3457 465 (by decide +kernel)) (Block.ok.part holds8_14 0 2867 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.part data8_13 126 3331)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_13 126 3331 (by decide +kernel))
