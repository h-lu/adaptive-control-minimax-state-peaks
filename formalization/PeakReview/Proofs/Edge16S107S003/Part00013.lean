module

public import PeakReview.Proofs.Edge16S107S003.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,243 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S003
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 2292 1654) (Block.part data7_7 0 1609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 2292 1654 (by decide +kernel)) (Block.ok.part holds7_7 0 1609 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_5 2924 1022) (Block.part data7_6 0 2292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 2924 1022 (by decide +kernel)) (Block.ok.part holds7_6 0 2292 (by decide +kernel)))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_4 3362 584) (Block.part data7_5 0 2924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 3362 584 (by decide +kernel)) (Block.ok.part holds7_5 0 2924 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_4 53 3309)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_4 53 3309 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 898 3048) (Block.part data7_4 0 53))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 898 3048 (by decide +kernel)) (Block.ok.part holds7_4 0 53 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 1770 2176) (Block.part data7_3 0 898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1770 2176 (by decide +kernel)) (Block.ok.part holds7_3 0 898 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2419 1527) (Block.part data7_2 0 1770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2419 1527 (by decide +kernel)) (Block.ok.part holds7_2 0 1770 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3092 853) (Block.part data7_1 0 2419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3092 853 (by decide +kernel)) (Block.ok.part holds7_1 0 2419 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3092)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3092 (by decide +kernel))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.part data6_17 126 3739)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_17 126 3739 (by decide +kernel))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_16 127 3738) (Block.part data6_17 0 126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 127 3738 (by decide +kernel)) (Block.ok.part holds6_17 0 126 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_15 181 3684) (Block.part data6_16 0 127))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 181 3684 (by decide +kernel)) (Block.ok.part holds6_16 0 127 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_14 236 3629) (Block.part data6_15 0 181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 236 3629 (by decide +kernel)) (Block.ok.part holds6_15 0 181 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_13 282 3583) (Block.part data6_14 0 236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 282 3583 (by decide +kernel)) (Block.ok.part holds6_14 0 236 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_12 364 3500) (Block.part data6_13 0 282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 364 3500 (by decide +kernel)) (Block.ok.part holds6_13 0 282 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_11 473 3392) (Block.part data6_12 0 364))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 473 3392 (by decide +kernel)) (Block.ok.part holds6_12 0 364 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_10 646 3219) (Block.part data6_11 0 473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 646 3219 (by decide +kernel)) (Block.ok.part holds6_11 0 473 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_9 838 3027) (Block.part data6_10 0 646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 838 3027 (by decide +kernel)) (Block.ok.part holds6_10 0 646 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_8 1065 2800) (Block.part data6_9 0 838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1065 2800 (by decide +kernel)) (Block.ok.part holds6_9 0 838 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_7 1165 2700) (Block.part data6_8 0 1065))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1165 2700 (by decide +kernel)) (Block.ok.part holds6_8 0 1065 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_6 1347 2517) (Block.part data6_7 0 1165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 1347 2517 (by decide +kernel)) (Block.ok.part holds6_7 0 1165 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_5 1561 2304) (Block.part data6_6 0 1347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1561 2304 (by decide +kernel)) (Block.ok.part holds6_6 0 1347 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_4 1879 1986) (Block.part data6_5 0 1561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1879 1986 (by decide +kernel)) (Block.ok.part holds6_5 0 1561 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_3 2294 1571) (Block.part data6_4 0 1879))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2294 1571 (by decide +kernel)) (Block.ok.part holds6_4 0 1879 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 2873 992) (Block.part data6_3 0 2294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2873 992 (by decide +kernel)) (Block.ok.part holds6_3 0 2294 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 3076 789) (Block.part data6_2 0 2873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 3076 789 (by decide +kernel)) (Block.ok.part holds6_2 0 2873 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 3564 300) (Block.part data6_1 0 3076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3564 300 (by decide +kernel)) (Block.ok.part holds6_1 0 3076 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 3564)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 3564 (by decide +kernel))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_17 3191 773) data5_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 3191 773 (by decide +kernel)) holds5_18)

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_16 2458 1507) (Block.part data5_17 0 3191))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 2458 1507 (by decide +kernel)) (Block.ok.part holds5_17 0 3191 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_15 1794 2170) (Block.part data5_16 0 2458))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 1794 2170 (by decide +kernel)) (Block.ok.part holds5_16 0 2458 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_14 1236 2729) (Block.part data5_15 0 1794))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1236 2729 (by decide +kernel)) (Block.ok.part holds5_15 0 1794 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_13 680 3284) (Block.part data5_14 0 1236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 680 3284 (by decide +kernel)) (Block.ok.part holds5_14 0 1236 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_12 207 3758) (Block.part data5_13 0 680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 207 3758 (by decide +kernel)) (Block.ok.part holds5_13 0 680 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_10 3732 233) (Block.add data5_11 (Block.part data5_12 0 207)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3732 233 (by decide +kernel)) (Block.ok.add holds5_11 (Block.ok.part holds5_12 0 207 (by decide +kernel))))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_9 3308 656) (Block.part data5_10 0 3732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3308 656 (by decide +kernel)) (Block.ok.part holds5_10 0 3732 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_8 2941 1024) (Block.part data5_9 0 3308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2941 1024 (by decide +kernel)) (Block.ok.part holds5_9 0 3308 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_7 2619 1345) (Block.part data5_8 0 2941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2619 1345 (by decide +kernel)) (Block.ok.part holds5_8 0 2941 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 2264 1701) (Block.part data5_7 0 2619))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2264 1701 (by decide +kernel)) (Block.ok.part holds5_7 0 2619 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 1985 1979) (Block.part data5_6 0 2264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 1985 1979 (by decide +kernel)) (Block.ok.part holds5_6 0 2264 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 1759 2206) (Block.part data5_5 0 1985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 1759 2206 (by decide +kernel)) (Block.ok.part holds5_5 0 1985 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 1348 2616) (Block.part data5_4 0 1759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1348 2616 (by decide +kernel)) (Block.ok.part holds5_4 0 1759 (by decide +kernel)))
