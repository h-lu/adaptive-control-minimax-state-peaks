module

public import PeakReview.Proofs.Edge16S110S006.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,139 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_13 1963 1914) (Block.part data8_14 0 800))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 1963 1914 (by decide +kernel)) (Block.ok.part holds8_14 0 800 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_12 3261 616) (Block.part data8_13 0 1963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3261 616 (by decide +kernel)) (Block.ok.part holds8_13 0 1963 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_12 629 2632)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_12 629 2632 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_11 1775 2102) (Block.part data8_12 0 629))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1775 2102 (by decide +kernel)) (Block.ok.part holds8_12 0 629 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_10 2958 919) (Block.part data8_11 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2958 919 (by decide +kernel)) (Block.ok.part holds8_11 0 1775 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.part data8_10 130 2828)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_10 130 2828 (by decide +kernel))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_9 944 2933) (Block.part data8_10 0 130))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 944 2933 (by decide +kernel)) (Block.ok.part holds8_10 0 130 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_8 1679 2198) (Block.part data8_9 0 944))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1679 2198 (by decide +kernel)) (Block.ok.part holds8_9 0 944 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_7 2409 1468) (Block.part data8_8 0 1679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2409 1468 (by decide +kernel)) (Block.ok.part holds8_8 0 1679 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_6 3204 673) (Block.part data8_7 0 2409))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 3204 673 (by decide +kernel)) (Block.ok.part holds8_7 0 2409 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.part data8_6 112 3092)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_6 112 3092 (by decide +kernel))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_5 1000 2877) (Block.part data8_6 0 112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 1000 2877 (by decide +kernel)) (Block.ok.part holds8_6 0 112 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 1963 1914) (Block.part data8_5 0 1000))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 1963 1914 (by decide +kernel)) (Block.ok.part holds8_5 0 1000 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 3054 823) (Block.part data8_4 0 1963))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3054 823 (by decide +kernel)) (Block.ok.part holds8_4 0 1963 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_3 373 2681)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 373 2681 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 1456 2421) (Block.part data8_3 0 373))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1456 2421 (by decide +kernel)) (Block.ok.part holds8_3 0 373 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 2365 1512) (Block.part data8_2 0 1456))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2365 1512 (by decide +kernel)) (Block.ok.part holds8_2 0 1456 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3198 678) (Block.part data8_1 0 2365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3198 678 (by decide +kernel)) (Block.ok.part holds8_1 0 2365 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3198)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3198 (by decide +kernel))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.part data7_23 370 3532)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_23 370 3532 (by decide +kernel))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_22 805 3096) (Block.part data7_23 0 370))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 805 3096 (by decide +kernel)) (Block.ok.part holds7_23 0 370 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_21 1275 2627) (Block.part data7_22 0 805))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 1275 2627 (by decide +kernel)) (Block.ok.part holds7_22 0 805 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_20 1880 2021) (Block.part data7_21 0 1275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 1880 2021 (by decide +kernel)) (Block.ok.part holds7_21 0 1275 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_19 2604 1298) (Block.part data7_20 0 1880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 2604 1298 (by decide +kernel)) (Block.ok.part holds7_20 0 1880 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_18 3287 614) (Block.part data7_19 0 2604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 3287 614 (by decide +kernel)) (Block.ok.part holds7_19 0 2604 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.part data7_18 81 3206)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_18 81 3206 (by decide +kernel))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_17 867 3034) (Block.part data7_18 0 81))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 867 3034 (by decide +kernel)) (Block.ok.part holds7_18 0 81 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_16 1431 2471) (Block.part data7_17 0 867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 1431 2471 (by decide +kernel)) (Block.ok.part holds7_17 0 867 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_15 2031 1870) (Block.part data7_16 0 1431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2031 1870 (by decide +kernel)) (Block.ok.part holds7_16 0 1431 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_14 2669 1233) (Block.part data7_15 0 2031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2669 1233 (by decide +kernel)) (Block.ok.part holds7_15 0 2031 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_13 3207 694) (Block.part data7_14 0 2669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 3207 694 (by decide +kernel)) (Block.ok.part holds7_14 0 2669 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_12 3888 13) (Block.part data7_13 0 3207))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 3888 13 (by decide +kernel)) (Block.ok.part holds7_13 0 3207 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.part data7_12 686 3202)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_12 686 3202 (by decide +kernel))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_11 1224 2678) (Block.part data7_12 0 686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1224 2678 (by decide +kernel)) (Block.ok.part holds7_12 0 686 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_10 1723 2178) (Block.part data7_11 0 1224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 1723 2178 (by decide +kernel)) (Block.ok.part holds7_11 0 1224 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_9 2194 1708) (Block.part data7_10 0 1723))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2194 1708 (by decide +kernel)) (Block.ok.part holds7_10 0 1723 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_8 2710 1191) (Block.part data7_9 0 2194))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2710 1191 (by decide +kernel)) (Block.ok.part holds7_9 0 2194 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 3238 664) (Block.part data7_8 0 2710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3238 664 (by decide +kernel)) (Block.ok.part holds7_8 0 2710 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 3699 202) (Block.part data7_7 0 3238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3699 202 (by decide +kernel)) (Block.ok.part holds7_7 0 3238 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_6 230 3469)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 230 3469 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 527 3374) (Block.part data7_6 0 230))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 527 3374 (by decide +kernel)) (Block.ok.part holds7_6 0 230 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 1005 2897) (Block.part data7_5 0 527))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1005 2897 (by decide +kernel)) (Block.ok.part holds7_5 0 527 (by decide +kernel)))
