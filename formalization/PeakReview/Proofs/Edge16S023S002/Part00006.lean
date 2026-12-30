module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S023S002.Data

/-! Terminal root 16. The kernel checks every transition on 162,870 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S023S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := data7_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds7_0

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.part data6_0 307 922)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 307 922 (by decide +kernel))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 307)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 307 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_1 1989 1505)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 1989 1505 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_1 612 1377)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 612 1377 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_0 2833 660) (Block.part data5_1 0 612))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2833 660 (by decide +kernel)) (Block.ok.part holds5_1 0 612 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_0 1901 932)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 1901 932 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.part data5_0 962 939)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 962 939 (by decide +kernel))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 962)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 962 (by decide +kernel))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.part data4_5 1147 2774)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 1147 2774 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_4 2531 1390) (Block.part data4_5 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2531 1390 (by decide +kernel)) (Block.ok.part holds4_5 0 1147 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_4 122 2409)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_4 122 2409 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_3 1683 2238) (Block.part data4_4 0 122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1683 2238 (by decide +kernel)) (Block.ok.part holds4_4 0 122 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_2 3280 641) (Block.part data4_3 0 1683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3280 641 (by decide +kernel)) (Block.ok.part holds4_3 0 1683 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_2 1136 2144)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 1136 2144 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_1 3111 810) (Block.part data4_2 0 1136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3111 810 (by decide +kernel)) (Block.ok.part holds4_2 0 1136 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_1 1236 1875)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_1 1236 1875 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_0 3261 660) (Block.part data4_1 0 1236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3261 660 (by decide +kernel)) (Block.ok.part holds4_1 0 1236 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.part data4_0 1715 1546)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 1715 1546 (by decide +kernel))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 1715)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 1715 (by decide +kernel))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.part data3_10 426 3527)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_10 426 3527 (by decide +kernel))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_9 1037 2915) (Block.part data3_10 0 426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 1037 2915 (by decide +kernel)) (Block.ok.part holds3_10 0 426 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_8 1665 2287) (Block.part data3_9 0 1037))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 1665 2287 (by decide +kernel)) (Block.ok.part holds3_9 0 1037 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_7 2212 1740) (Block.part data3_8 0 1665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 2212 1740 (by decide +kernel)) (Block.ok.part holds3_8 0 1665 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_6 3115 837) (Block.part data3_7 0 2212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3115 837 (by decide +kernel)) (Block.ok.part holds3_7 0 2212 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.part data3_6 236 2879)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 236 2879 (by decide +kernel))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_5 1360 2593) (Block.part data3_6 0 236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 1360 2593 (by decide +kernel)) (Block.ok.part holds3_6 0 236 (by decide +kernel)))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_4 2473 1479) (Block.part data3_5 0 1360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2473 1479 (by decide +kernel)) (Block.ok.part holds3_5 0 1360 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_3 3663 289) (Block.part data3_4 0 2473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 3663 289 (by decide +kernel)) (Block.ok.part holds3_4 0 2473 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.part data3_3 842 2821)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 842 2821 (by decide +kernel))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_2 2200 1752) (Block.part data3_3 0 842))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 2200 1752 (by decide +kernel)) (Block.ok.part holds3_3 0 842 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_1 3724 228) (Block.part data3_2 0 2200))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 3724 228 (by decide +kernel)) (Block.ok.part holds3_2 0 2200 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_1 1190 2534)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_1 1190 2534 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2637 1315) (Block.part data3_1 0 1190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2637 1315 (by decide +kernel)) (Block.ok.part holds3_1 0 1190 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2637)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2637 (by decide +kernel))

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_13 3556 243) data2_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3556 243 (by decide +kernel)) holds2_14)

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_12 3506 293) (Block.part data2_13 0 3556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 3506 293 (by decide +kernel)) (Block.ok.part holds2_13 0 3556 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_11 3299 500) (Block.part data2_12 0 3506))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 3299 500 (by decide +kernel)) (Block.ok.part holds2_12 0 3506 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_10 3204 595) (Block.part data2_11 0 3299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 3204 595 (by decide +kernel)) (Block.ok.part holds2_11 0 3299 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_9 3121 678) (Block.part data2_10 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 3121 678 (by decide +kernel)) (Block.ok.part holds2_10 0 3204 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_8 3066 733) (Block.part data2_9 0 3121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3066 733 (by decide +kernel)) (Block.ok.part holds2_9 0 3121 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_7 3059 740) (Block.part data2_8 0 3066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3059 740 (by decide +kernel)) (Block.ok.part holds2_8 0 3066 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_6 3196 603) (Block.part data2_7 0 3059))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 3196 603 (by decide +kernel)) (Block.ok.part holds2_7 0 3059 (by decide +kernel)))
