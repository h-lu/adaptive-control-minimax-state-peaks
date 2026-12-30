module

public import PeakReview.Proofs.Edge16S084S004.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,757 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 2527 1447) (Block.part data6_2 0 1433))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2527 1447 (by decide +kernel)) (Block.ok.part holds6_2 0 1433 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 3349 625) (Block.part data6_1 0 2527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3349 625 (by decide +kernel)) (Block.ok.part holds6_1 0 2527 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 3349)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 3349 (by decide +kernel))

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.part data5_19 643 3313)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_19 643 3313 (by decide +kernel))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_18 1125 2830) (Block.part data5_19 0 643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 1125 2830 (by decide +kernel)) (Block.ok.part holds5_19 0 643 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_17 1510 2445) (Block.part data5_18 0 1125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 1510 2445 (by decide +kernel)) (Block.ok.part holds5_18 0 1125 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_16 1943 2012) (Block.part data5_17 0 1510))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 1943 2012 (by decide +kernel)) (Block.ok.part holds5_17 0 1510 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_15 2353 1602) (Block.part data5_16 0 1943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 2353 1602 (by decide +kernel)) (Block.ok.part holds5_16 0 1943 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_14 2699 1256) (Block.part data5_15 0 2353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 2699 1256 (by decide +kernel)) (Block.ok.part holds5_15 0 2353 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_13 3104 852) (Block.part data5_14 0 2699))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 3104 852 (by decide +kernel)) (Block.ok.part holds5_14 0 2699 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_12 3359 596) (Block.part data5_13 0 3104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 3359 596 (by decide +kernel)) (Block.ok.part holds5_13 0 3104 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_11 3845 110) (Block.part data5_12 0 3359))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 3845 110 (by decide +kernel)) (Block.ok.part holds5_12 0 3359 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.part data5_11 415 3430)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_11 415 3430 (by decide +kernel))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_10 744 3211) (Block.part data5_11 0 415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 744 3211 (by decide +kernel)) (Block.ok.part holds5_11 0 415 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_9 1035 2920) (Block.part data5_10 0 744))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1035 2920 (by decide +kernel)) (Block.ok.part holds5_10 0 744 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_8 1316 2639) (Block.part data5_9 0 1035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1316 2639 (by decide +kernel)) (Block.ok.part holds5_9 0 1035 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_7 1568 2387) (Block.part data5_8 0 1316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1568 2387 (by decide +kernel)) (Block.ok.part holds5_8 0 1316 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_6 1842 2114) (Block.part data5_7 0 1568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1842 2114 (by decide +kernel)) (Block.ok.part holds5_7 0 1568 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 2246 1709) (Block.part data5_6 0 1842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2246 1709 (by decide +kernel)) (Block.ok.part holds5_6 0 1842 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 2858 1097) (Block.part data5_5 0 2246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2858 1097 (by decide +kernel)) (Block.ok.part holds5_5 0 2246 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 3274 681) (Block.part data5_4 0 2858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3274 681 (by decide +kernel)) (Block.ok.part holds5_4 0 2858 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 3734 221) (Block.part data5_3 0 3274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3734 221 (by decide +kernel)) (Block.ok.part holds5_3 0 3274 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_2 9 3725)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 9 3725 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 164 3791) (Block.part data5_2 0 9))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 164 3791 (by decide +kernel)) (Block.ok.part holds5_2 0 9 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 164 (by decide +kernel)))

theorem holds3_19 : Block.ok 16 data3_19 :=
  Block.pass (b := (Block.add (Block.part data4_20 3552 346) data4_21)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 3552 346 (by decide +kernel)) holds4_21)

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_19 3214 684) (Block.part data4_20 0 3552))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 3214 684 (by decide +kernel)) (Block.ok.part holds4_20 0 3552 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_18 2751 1147) (Block.part data4_19 0 3214))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 2751 1147 (by decide +kernel)) (Block.ok.part holds4_19 0 3214 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_17 2345 1553) (Block.part data4_18 0 2751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 2345 1553 (by decide +kernel)) (Block.ok.part holds4_18 0 2751 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_16 1950 1948) (Block.part data4_17 0 2345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 1950 1948 (by decide +kernel)) (Block.ok.part holds4_17 0 2345 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_15 1518 2380) (Block.part data4_16 0 1950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 1518 2380 (by decide +kernel)) (Block.ok.part holds4_16 0 1950 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_14 1135 2762) (Block.part data4_15 0 1518))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 1135 2762 (by decide +kernel)) (Block.ok.part holds4_15 0 1518 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_13 736 3162) (Block.part data4_14 0 1135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 736 3162 (by decide +kernel)) (Block.ok.part holds4_14 0 1135 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_12 370 3528) (Block.part data4_13 0 736))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 370 3528 (by decide +kernel)) (Block.ok.part holds4_13 0 736 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_10 3783 115) (Block.add data4_11 (Block.part data4_12 0 370)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 3783 115 (by decide +kernel)) (Block.ok.add holds4_11 (Block.ok.part holds4_12 0 370 (by decide +kernel))))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_9 3366 532) (Block.part data4_10 0 3783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3366 532 (by decide +kernel)) (Block.ok.part holds4_10 0 3783 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_8 2773 1125) (Block.part data4_9 0 3366))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 2773 1125 (by decide +kernel)) (Block.ok.part holds4_9 0 3366 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_7 2215 1682) (Block.part data4_8 0 2773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2215 1682 (by decide +kernel)) (Block.ok.part holds4_8 0 2773 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 1618 2280) (Block.part data4_7 0 2215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1618 2280 (by decide +kernel)) (Block.ok.part holds4_7 0 2215 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 1410 2488) (Block.part data4_6 0 1618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1410 2488 (by decide +kernel)) (Block.ok.part holds4_6 0 1618 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 1213 2685) (Block.part data4_5 0 1410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1213 2685 (by decide +kernel)) (Block.ok.part holds4_5 0 1410 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 1085 2813) (Block.part data4_4 0 1213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1085 2813 (by decide +kernel)) (Block.ok.part holds4_4 0 1213 (by decide +kernel)))
