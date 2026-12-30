module

public import PeakReview.Proofs.Edge16S104S011.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,016 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_18 2786 1221) (Block.part data6_19 0 3751))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2786 1221 (by decide +kernel)) (Block.ok.part holds6_19 0 3751 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 1766 2241) (Block.part data6_18 0 2786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 1766 2241 (by decide +kernel)) (Block.ok.part holds6_18 0 2786 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 809 3197) (Block.part data6_17 0 1766))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 809 3197 (by decide +kernel)) (Block.ok.part holds6_17 0 1766 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_14 3936 71) (Block.add data6_15 (Block.part data6_16 0 809)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 3936 71 (by decide +kernel)) (Block.ok.add holds6_15 (Block.ok.part holds6_16 0 809 (by decide +kernel))))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 3159 848) (Block.part data6_14 0 3936))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3159 848 (by decide +kernel)) (Block.ok.part holds6_14 0 3936 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 2372 1634) (Block.part data6_13 0 3159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2372 1634 (by decide +kernel)) (Block.ok.part holds6_13 0 3159 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 1643 2364) (Block.part data6_12 0 2372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1643 2364 (by decide +kernel)) (Block.ok.part holds6_12 0 2372 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 931 3076) (Block.part data6_11 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 931 3076 (by decide +kernel)) (Block.ok.part holds6_11 0 1643 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 319 3688) (Block.part data6_10 0 931))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 319 3688 (by decide +kernel)) (Block.ok.part holds6_10 0 931 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 3645 362) (Block.add data6_8 (Block.part data6_9 0 319)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 3645 362 (by decide +kernel)) (Block.ok.add holds6_8 (Block.ok.part holds6_9 0 319 (by decide +kernel))))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 2928 1079) (Block.part data6_7 0 3645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2928 1079 (by decide +kernel)) (Block.ok.part holds6_7 0 3645 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 2370 1637) (Block.part data6_6 0 2928))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2370 1637 (by decide +kernel)) (Block.ok.part holds6_6 0 2928 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 1929 2077) (Block.part data6_5 0 2370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1929 2077 (by decide +kernel)) (Block.ok.part holds6_5 0 2370 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 1507 2500) (Block.part data6_4 0 1929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1507 2500 (by decide +kernel)) (Block.ok.part holds6_4 0 1929 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1049 2958) (Block.part data6_3 0 1507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1049 2958 (by decide +kernel)) (Block.ok.part holds6_3 0 1507 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 559 3448) (Block.part data6_2 0 1049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 559 3448 (by decide +kernel)) (Block.ok.part holds6_2 0 1049 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 559))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 559 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_25 2746 1140) data5_26)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_25 2746 1140 (by decide +kernel)) holds5_26)

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_24 1700 2187) (Block.part data5_25 0 2746))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_24 1700 2187 (by decide +kernel)) (Block.ok.part holds5_25 0 2746 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_23 634 3252) (Block.part data5_24 0 1700))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 634 3252 (by decide +kernel)) (Block.ok.part holds5_24 0 1700 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_21 3352 535) (Block.add data5_22 (Block.part data5_23 0 634)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 3352 535 (by decide +kernel)) (Block.ok.add holds5_22 (Block.ok.part holds5_23 0 634 (by decide +kernel))))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_20 2009 1877) (Block.part data5_21 0 3352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 2009 1877 (by decide +kernel)) (Block.ok.part holds5_21 0 3352 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_19 767 3119) (Block.part data5_20 0 2009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 767 3119 (by decide +kernel)) (Block.ok.part holds5_20 0 2009 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_17 3347 539) (Block.add data5_18 (Block.part data5_19 0 767)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 3347 539 (by decide +kernel)) (Block.ok.add holds5_18 (Block.ok.part holds5_19 0 767 (by decide +kernel))))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_16 2043 1844) (Block.part data5_17 0 3347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 2043 1844 (by decide +kernel)) (Block.ok.part holds5_17 0 3347 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_15 1052 2834) (Block.part data5_16 0 2043))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 1052 2834 (by decide +kernel)) (Block.ok.part holds5_16 0 2043 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_14 26 3860) (Block.part data5_15 0 1052))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 26 3860 (by decide +kernel)) (Block.ok.part holds5_15 0 1052 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 2903 983) (Block.add data5_13 (Block.part data5_14 0 26)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 2903 983 (by decide +kernel)) (Block.ok.add holds5_13 (Block.ok.part holds5_14 0 26 (by decide +kernel))))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 1780 2106) (Block.part data5_12 0 2903))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 1780 2106 (by decide +kernel)) (Block.ok.part holds5_12 0 2903 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_10 678 3209) (Block.part data5_11 0 1780))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 678 3209 (by decide +kernel)) (Block.ok.part holds5_11 0 1780 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 3353 534) (Block.add data5_9 (Block.part data5_10 0 678)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3353 534 (by decide +kernel)) (Block.ok.add holds5_9 (Block.ok.part holds5_10 0 678 (by decide +kernel))))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 2375 1511) (Block.part data5_8 0 3353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2375 1511 (by decide +kernel)) (Block.ok.part holds5_8 0 3353 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 1313 2573) (Block.part data5_7 0 2375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1313 2573 (by decide +kernel)) (Block.ok.part holds5_7 0 2375 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_5 353 3534) (Block.part data5_6 0 1313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 353 3534 (by decide +kernel)) (Block.ok.part holds5_6 0 1313 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 3181 705) (Block.add data5_4 (Block.part data5_5 0 353)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3181 705 (by decide +kernel)) (Block.ok.add holds5_4 (Block.ok.part holds5_5 0 353 (by decide +kernel))))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 2111 1776) (Block.part data5_3 0 3181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2111 1776 (by decide +kernel)) (Block.ok.part holds5_3 0 3181 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1055 2831) (Block.part data5_2 0 2111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1055 2831 (by decide +kernel)) (Block.ok.part holds5_2 0 2111 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1055 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_19 3357 669) data4_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 3357 669 (by decide +kernel)) holds4_20)

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_18 2745 1281) (Block.part data4_19 0 3357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 2745 1281 (by decide +kernel)) (Block.ok.part holds4_19 0 3357 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_17 2122 1904) (Block.part data4_18 0 2745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 2122 1904 (by decide +kernel)) (Block.ok.part holds4_18 0 2745 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 1488 2538) (Block.part data4_17 0 2122))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 1488 2538 (by decide +kernel)) (Block.ok.part holds4_17 0 2122 (by decide +kernel)))
