module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S092S002.Data

/-! Terminal root 16. The kernel checks every transition on 157,335 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092S002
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

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 617 993)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 617 993 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 617)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 617 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.part data5_1 1011 1083)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1011 1083 (by decide +kernel))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_0 1843 251) (Block.part data5_1 0 1011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 1843 251 (by decide +kernel)) (Block.ok.part holds5_1 0 1011 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 740 1103)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 740 1103 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 740)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 740 (by decide +kernel))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_3 1221 1938)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 1221 1938 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 2098 1061) (Block.part data4_3 0 1221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2098 1061 (by decide +kernel)) (Block.ok.part holds4_3 0 1221 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_1 2902 257) (Block.part data4_2 0 2098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 2902 257 (by decide +kernel)) (Block.ok.part holds4_2 0 2098 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.part data4_1 811 2091)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 811 2091 (by decide +kernel))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 1906 1253) (Block.part data4_1 0 811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 1906 1253 (by decide +kernel)) (Block.ok.part holds4_1 0 811 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1906)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1906 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_5 1512 2433)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_5 1512 2433 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_4 3017 927) (Block.part data3_5 0 1512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 3017 927 (by decide +kernel)) (Block.ok.part holds3_5 0 1512 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.part data3_4 402 2615)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_4 402 2615 (by decide +kernel))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 1570 2375) (Block.part data3_4 0 402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1570 2375 (by decide +kernel)) (Block.ok.part holds3_4 0 402 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_2 2808 1136) (Block.part data3_3 0 1570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2808 1136 (by decide +kernel)) (Block.ok.part holds3_3 0 1570 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.part data3_2 282 2526)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 282 2526 (by decide +kernel))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 1642 2303) (Block.part data3_2 0 282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 1642 2303 (by decide +kernel)) (Block.ok.part holds3_2 0 282 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2929 1015) (Block.part data3_1 0 1642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2929 1015 (by decide +kernel)) (Block.ok.part holds3_1 0 1642 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2929)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2929 (by decide +kernel))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.part data2_8 296 3304)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_8 296 3304 (by decide +kernel))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 678 2921) (Block.part data2_8 0 296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 678 2921 (by decide +kernel)) (Block.ok.part holds2_8 0 296 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 1028 2571) (Block.part data2_7 0 678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1028 2571 (by decide +kernel)) (Block.ok.part holds2_7 0 678 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_5 1216 2383) (Block.part data2_6 0 1028))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1216 2383 (by decide +kernel)) (Block.ok.part holds2_6 0 1028 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_4 1339 2261) (Block.part data2_5 0 1216))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1339 2261 (by decide +kernel)) (Block.ok.part holds2_5 0 1216 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 1534 2065) (Block.part data2_4 0 1339))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1534 2065 (by decide +kernel)) (Block.ok.part holds2_4 0 1339 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 2106 1493) (Block.part data2_3 0 1534))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 2106 1493 (by decide +kernel)) (Block.ok.part holds2_3 0 1534 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 2698 901) (Block.part data2_2 0 2106))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 2698 901 (by decide +kernel)) (Block.ok.part holds2_2 0 2106 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3302 297) (Block.part data2_1 0 2698))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3302 297 (by decide +kernel)) (Block.ok.part holds2_1 0 2698 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3302)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3302 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_9 233 3697)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_9 233 3697 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_8 702 3228) (Block.part data1_9 0 233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 702 3228 (by decide +kernel)) (Block.ok.part holds1_9 0 233 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_7 972 2958) (Block.part data1_8 0 702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 972 2958 (by decide +kernel)) (Block.ok.part holds1_8 0 702 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_6 1291 2639) (Block.part data1_7 0 972))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1291 2639 (by decide +kernel)) (Block.ok.part holds1_7 0 972 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_5 1344 2586) (Block.part data1_6 0 1291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1344 2586 (by decide +kernel)) (Block.ok.part holds1_6 0 1291 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_4 1302 2628) (Block.part data1_5 0 1344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1302 2628 (by decide +kernel)) (Block.ok.part holds1_5 0 1344 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_3 1586 2344) (Block.part data1_4 0 1302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 1586 2344 (by decide +kernel)) (Block.ok.part holds1_4 0 1302 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 2129 1801) (Block.part data1_3 0 1586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 2129 1801 (by decide +kernel)) (Block.ok.part holds1_3 0 1586 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2796 1134) (Block.part data1_2 0 2129))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2796 1134 (by decide +kernel)) (Block.ok.part holds1_2 0 2129 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3465 465) (Block.part data1_1 0 2796))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3465 465 (by decide +kernel)) (Block.ok.part holds1_1 0 2796 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3465)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3465 (by decide +kernel))
