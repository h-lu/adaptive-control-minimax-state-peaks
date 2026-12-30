module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S086S005.Data

/-! Terminal root 16. The kernel checks every transition on 165,755 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086S005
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

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 196 288)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 196 288 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 196)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 196 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_1 1169 1036)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1169 1036 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.part data7_1 369 800)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 369 800 (by decide +kernel))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_0 1876 329) (Block.part data7_1 0 369))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 1876 329 (by decide +kernel)) (Block.ok.part holds7_1 0 369 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_0 1142 734)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1142 734 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_0 653 489)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 653 489 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 279 374)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 279 374 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 279)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 279 (by decide +kernel))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.part data6_6 1626 2039)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_6 1626 2039 (by decide +kernel))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.part data6_6 18 1608)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_6 18 1608 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_5 1875 1789) (Block.part data6_6 0 18))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 1875 1789 (by decide +kernel)) (Block.ok.part holds6_6 0 18 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.part data6_5 212 1663)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 212 1663 (by decide +kernel))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_4 2015 1649) (Block.part data6_5 0 212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2015 1649 (by decide +kernel)) (Block.ok.part holds6_5 0 212 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.part data6_4 152 1863)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_4 152 1863 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_3 2000 1665) (Block.part data6_4 0 152))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2000 1665 (by decide +kernel)) (Block.ok.part holds6_4 0 152 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_3 117 1883)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 117 1883 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_2 1880 1784) (Block.part data6_3 0 117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1880 1784 (by decide +kernel)) (Block.ok.part holds6_3 0 117 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_2 7 1873)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 7 1873 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 1890 1774) (Block.part data6_2 0 7))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1890 1774 (by decide +kernel)) (Block.ok.part holds6_2 0 7 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 155 1735)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 155 1735 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1962 1702) (Block.part data6_1 0 155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1962 1702 (by decide +kernel)) (Block.ok.part holds6_1 0 155 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1962)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1962 (by decide +kernel))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.part data5_13 939 3006)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_13 939 3006 (by decide +kernel))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_12 2024 1921) (Block.part data5_13 0 939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 2024 1921 (by decide +kernel)) (Block.ok.part holds5_13 0 939 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_11 2962 983) (Block.part data5_12 0 2024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 2962 983 (by decide +kernel)) (Block.ok.part holds5_12 0 2024 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_10 3816 129) (Block.part data5_11 0 2962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 3816 129 (by decide +kernel)) (Block.ok.part holds5_11 0 2962 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.part data5_10 495 3321)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_10 495 3321 (by decide +kernel))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_9 855 3090) (Block.part data5_10 0 495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 855 3090 (by decide +kernel)) (Block.ok.part holds5_10 0 495 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_8 1507 2438) (Block.part data5_9 0 855))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1507 2438 (by decide +kernel)) (Block.ok.part holds5_9 0 855 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_7 2211 1733) (Block.part data5_8 0 1507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2211 1733 (by decide +kernel)) (Block.ok.part holds5_8 0 1507 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_6 2933 1012) (Block.part data5_7 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2933 1012 (by decide +kernel)) (Block.ok.part holds5_7 0 2211 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_5 3437 508) (Block.part data5_6 0 2933))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3437 508 (by decide +kernel)) (Block.ok.part holds5_6 0 2933 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_5 17 3420)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_5 17 3420 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 653 3292) (Block.part data5_5 0 17))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 653 3292 (by decide +kernel)) (Block.ok.part holds5_5 0 17 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 1279 2666) (Block.part data5_4 0 653))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1279 2666 (by decide +kernel)) (Block.ok.part holds5_4 0 653 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 2022 1923) (Block.part data5_3 0 1279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2022 1923 (by decide +kernel)) (Block.ok.part holds5_3 0 1279 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2801 1144) (Block.part data5_2 0 2022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2801 1144 (by decide +kernel)) (Block.ok.part holds5_2 0 2022 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3394 550) (Block.part data5_1 0 2801))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3394 550 (by decide +kernel)) (Block.ok.part holds5_1 0 2801 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3394)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3394 (by decide +kernel))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.part data4_16 133 3862)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_16 133 3862 (by decide +kernel))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_15 320 3674) (Block.part data4_16 0 133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 320 3674 (by decide +kernel)) (Block.ok.part holds4_16 0 133 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_14 241 3754) (Block.part data4_15 0 320))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 241 3754 (by decide +kernel)) (Block.ok.part holds4_15 0 320 (by decide +kernel)))
