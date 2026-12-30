module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S051S005.Data

/-! Terminal root 16. The kernel checks every transition on 158,617 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S051S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 884 701)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 884 701 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 367 517)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 367 517 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 367)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 367 (by decide +kernel))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.part data4_2 1569 1446)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1569 1446 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 247 1322)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 247 1322 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 1922 1092) (Block.part data4_2 0 247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1922 1092 (by decide +kernel)) (Block.ok.part holds4_2 0 247 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 391 1531)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 391 1531 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 2046 968) (Block.part data4_1 0 391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2046 968 (by decide +kernel)) (Block.ok.part holds4_1 0 391 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1036 1010)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1036 1010 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1036)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1036 (by decide +kernel))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.part data3_6 582 3217)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 582 3217 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_5 1294 2505) (Block.part data3_6 0 582))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1294 2505 (by decide +kernel)) (Block.ok.part holds3_6 0 582 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_4 2319 1479) (Block.part data3_5 0 1294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2319 1479 (by decide +kernel)) (Block.ok.part holds3_5 0 1294 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_3 3541 258) (Block.part data3_4 0 2319))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3541 258 (by decide +kernel)) (Block.ok.part holds3_4 0 2319 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_3 1019 2522)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 1019 2522 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_2 2241 1557) (Block.part data3_3 0 1019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2241 1557 (by decide +kernel)) (Block.ok.part holds3_3 0 1019 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 3464 335) (Block.part data3_2 0 2241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3464 335 (by decide +kernel)) (Block.ok.part holds3_2 0 2241 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 1020 2444)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 1020 2444 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2432 1366) (Block.part data3_1 0 1020))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2432 1366 (by decide +kernel)) (Block.ok.part holds3_1 0 1020 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2432)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2432 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 2839 907) data2_9)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 2839 907 (by decide +kernel)) holds2_9)

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 2369 1378) (Block.part data2_8 0 2839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 2369 1378 (by decide +kernel)) (Block.ok.part holds2_8 0 2839 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 2292 1454) (Block.part data2_7 0 2369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2292 1454 (by decide +kernel)) (Block.ok.part holds2_7 0 2369 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 2411 1335) (Block.part data2_6 0 2292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2411 1335 (by decide +kernel)) (Block.ok.part holds2_6 0 2292 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 2428 1319) (Block.part data2_5 0 2411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 2428 1319 (by decide +kernel)) (Block.ok.part holds2_5 0 2411 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 2623 1123) (Block.part data2_4 0 2428))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2623 1123 (by decide +kernel)) (Block.ok.part holds2_4 0 2428 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2938 809) (Block.part data2_3 0 2623))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2938 809 (by decide +kernel)) (Block.ok.part holds2_3 0 2623 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3157 589) (Block.part data2_2 0 2938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3157 589 (by decide +kernel)) (Block.ok.part holds2_2 0 2938 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3394 352) (Block.part data2_1 0 3157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3394 352 (by decide +kernel)) (Block.ok.part holds2_1 0 3157 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3394)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3394 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_9 373 3628)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_9 373 3628 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 759 3242) (Block.part data1_9 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 759 3242 (by decide +kernel)) (Block.ok.part holds1_9 0 373 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 1234 2767) (Block.part data1_8 0 759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 1234 2767 (by decide +kernel)) (Block.ok.part holds1_8 0 759 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 1842 2158) (Block.part data1_7 0 1234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1842 2158 (by decide +kernel)) (Block.ok.part holds1_7 0 1234 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 2375 1626) (Block.part data1_6 0 1842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2375 1626 (by decide +kernel)) (Block.ok.part holds1_6 0 1842 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 2693 1308) (Block.part data1_5 0 2375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2693 1308 (by decide +kernel)) (Block.ok.part holds1_5 0 2375 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 3048 952) (Block.part data1_4 0 2693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3048 952 (by decide +kernel)) (Block.ok.part holds1_4 0 2693 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 3405 596) (Block.part data1_3 0 3048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 3405 596 (by decide +kernel)) (Block.ok.part holds1_3 0 3048 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 3620 381) (Block.part data1_2 0 3405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 3620 381 (by decide +kernel)) (Block.ok.part holds1_2 0 3405 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3884 116) (Block.part data1_1 0 3620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3884 116 (by decide +kernel)) (Block.ok.part holds1_1 0 3620 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3884)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3884 (by decide +kernel))
