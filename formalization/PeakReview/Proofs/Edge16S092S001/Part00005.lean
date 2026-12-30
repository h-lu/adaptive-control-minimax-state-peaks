module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S092S001.Data

/-! Terminal root 16. The kernel checks every transition on 122,744 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := data6_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds6_0

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 309 508)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 309 508 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 309)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 309 (by decide +kernel))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 947 1503)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 947 1503 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 2251 198) (Block.part data4_1 0 947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2251 198 (by decide +kernel)) (Block.ok.part holds4_1 0 947 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1083 1168)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1083 1168 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1083)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1083 (by decide +kernel))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_3 874 2597)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 874 2597 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_2 2109 1361) (Block.part data3_3 0 874))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2109 1361 (by decide +kernel)) (Block.ok.part holds3_3 0 874 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_2 244 1865)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 244 1865 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 1824 1647) (Block.part data3_2 0 244))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1824 1647 (by decide +kernel)) (Block.ok.part holds3_2 0 244 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_0 3437 33) (Block.part data3_1 0 1824))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 3437 33 (by decide +kernel)) (Block.ok.part holds3_1 0 1824 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 1658 1779)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 1658 1779 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 1658)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 1658 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.part data2_6 299 3216)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_6 299 3216 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_5 781 2734) (Block.part data2_6 0 299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 781 2734 (by decide +kernel)) (Block.ok.part holds2_6 0 299 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_4 1399 2116) (Block.part data2_5 0 781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1399 2116 (by decide +kernel)) (Block.ok.part holds2_5 0 781 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_3 2161 1353) (Block.part data2_4 0 1399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 2161 1353 (by decide +kernel)) (Block.ok.part holds2_4 0 1399 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_2 2926 589) (Block.part data2_3 0 2161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2926 589 (by decide +kernel)) (Block.ok.part holds2_3 0 2161 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_2 331 2595)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 331 2595 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 1228 2287) (Block.part data2_2 0 331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1228 2287 (by decide +kernel)) (Block.ok.part holds2_2 0 331 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 2293 1221) (Block.part data2_1 0 1228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2293 1221 (by decide +kernel)) (Block.ok.part holds2_1 0 1228 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 2293)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 2293 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_8 418 3497)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_8 418 3497 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_7 814 3100) (Block.part data1_8 0 418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 814 3100 (by decide +kernel)) (Block.ok.part holds1_8 0 418 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_6 1328 2586) (Block.part data1_7 0 814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1328 2586 (by decide +kernel)) (Block.ok.part holds1_7 0 814 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_5 2042 1872) (Block.part data1_6 0 1328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 2042 1872 (by decide +kernel)) (Block.ok.part holds1_6 0 1328 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 2954 961) (Block.part data1_5 0 2042))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 2954 961 (by decide +kernel)) (Block.ok.part holds1_5 0 2042 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 3746 168) (Block.part data1_4 0 2954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3746 168 (by decide +kernel)) (Block.ok.part holds1_4 0 2954 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_3 509 3237)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 509 3237 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1265 2649) (Block.part data1_3 0 509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1265 2649 (by decide +kernel)) (Block.ok.part holds1_3 0 509 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 1994 1920) (Block.part data1_2 0 1265))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 1994 1920 (by decide +kernel)) (Block.ok.part holds1_2 0 1265 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 2798 1116) (Block.part data1_1 0 1994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 2798 1116 (by decide +kernel)) (Block.ok.part holds1_1 0 1994 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 2798)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 2798 (by decide +kernel))
