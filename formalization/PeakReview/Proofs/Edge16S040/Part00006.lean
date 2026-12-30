module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S040.Data

/-! Terminal root 16. The kernel checks every transition on 160,678 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S040
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds34_0 : Block.ok 16 data34_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds33_0 : Block.ok 16 data33_0 :=
  Block.pass (b := data34_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds34_0

theorem holds32_0 : Block.ok 16 data32_0 :=
  Block.pass (b := data33_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_0 : Block.ok 16 data31_0 :=
  Block.pass (b := data32_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := data31_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds31_0

theorem holds29_1 : Block.ok 16 data29_1 :=
  Block.pass (b := (Block.part data30_0 551 970)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 551 970 (by decide +kernel))

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 551)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 551 (by decide +kernel))

theorem holds28_4 : Block.ok 16 data28_4 :=
  Block.pass (b := (Block.part data29_1 1497 1130)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_1 1497 1130 (by decide +kernel))

theorem holds28_3 : Block.ok 16 data28_3 :=
  Block.pass (b := (Block.part data29_1 104 1393)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_1 104 1393 (by decide +kernel))

theorem holds28_2 : Block.ok 16 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_0 1599 1028) (Block.part data29_1 0 104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 1599 1028 (by decide +kernel)) (Block.ok.part holds29_1 0 104 (by decide +kernel)))

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.part data29_0 851 748)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 851 748 (by decide +kernel))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 851)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 851 (by decide +kernel))

theorem holds27_14 : Block.ok 16 data27_14 :=
  Block.pass (b := (Block.part data28_4 2730 1101)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_4 2730 1101 (by decide +kernel))

theorem holds27_13 : Block.ok 16 data27_13 :=
  Block.pass (b := (Block.part data28_4 1728 1002)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_4 1728 1002 (by decide +kernel))

theorem holds27_12 : Block.ok 16 data27_12 :=
  Block.pass (b := (Block.part data28_4 694 1034)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_4 694 1034 (by decide +kernel))

theorem holds27_11 : Block.ok 16 data27_11 :=
  Block.pass (b := (Block.add (Block.part data28_3 3293 537) (Block.part data28_4 0 694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 3293 537 (by decide +kernel)) (Block.ok.part holds28_4 0 694 (by decide +kernel)))

theorem holds27_10 : Block.ok 16 data27_10 :=
  Block.pass (b := (Block.part data28_3 1823 1470)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_3 1823 1470 (by decide +kernel))

theorem holds27_9 : Block.ok 16 data27_9 :=
  Block.pass (b := (Block.part data28_3 356 1467)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_3 356 1467 (by decide +kernel))

theorem holds27_8 : Block.ok 16 data27_8 :=
  Block.pass (b := (Block.add (Block.part data28_2 2909 921) (Block.part data28_3 0 356))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 2909 921 (by decide +kernel)) (Block.ok.part holds28_3 0 356 (by decide +kernel)))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.part data28_2 1599 1310)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_2 1599 1310 (by decide +kernel))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.part data28_2 504 1095)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_2 504 1095 (by decide +kernel))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_1 3256 574) (Block.part data28_2 0 504))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 3256 574 (by decide +kernel)) (Block.ok.part holds28_2 0 504 (by decide +kernel)))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.part data28_1 1835 1421)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 1835 1421 (by decide +kernel))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.part data28_1 179 1656)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 179 1656 (by decide +kernel))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_0 2737 1093) (Block.part data28_1 0 179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 2737 1093 (by decide +kernel)) (Block.ok.part holds28_1 0 179 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 981 1756)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 981 1756 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 981)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 981 (by decide +kernel))

theorem holds26_19 : Block.ok 16 data26_19 :=
  Block.pass (b := (Block.part data27_14 110 3714)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_14 110 3714 (by decide +kernel))

theorem holds26_18 : Block.ok 16 data26_18 :=
  Block.pass (b := (Block.add (Block.part data27_13 269 3555) (Block.part data27_14 0 110))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_13 269 3555 (by decide +kernel)) (Block.ok.part holds27_14 0 110 (by decide +kernel)))

theorem holds26_17 : Block.ok 16 data26_17 :=
  Block.pass (b := (Block.add (Block.part data27_12 670 3154) (Block.part data27_13 0 269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_12 670 3154 (by decide +kernel)) (Block.ok.part holds27_13 0 269 (by decide +kernel)))

theorem holds26_16 : Block.ok 16 data26_16 :=
  Block.pass (b := (Block.add (Block.part data27_11 888 2935) (Block.part data27_12 0 670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_11 888 2935 (by decide +kernel)) (Block.ok.part holds27_12 0 670 (by decide +kernel)))

theorem holds26_15 : Block.ok 16 data26_15 :=
  Block.pass (b := (Block.add (Block.part data27_10 916 2908) (Block.part data27_11 0 888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_10 916 2908 (by decide +kernel)) (Block.ok.part holds27_11 0 888 (by decide +kernel)))

theorem holds26_14 : Block.ok 16 data26_14 :=
  Block.pass (b := (Block.add (Block.part data27_9 857 2967) (Block.part data27_10 0 916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_9 857 2967 (by decide +kernel)) (Block.ok.part holds27_10 0 916 (by decide +kernel)))

theorem holds26_13 : Block.ok 16 data26_13 :=
  Block.pass (b := (Block.add (Block.part data27_8 1239 2585) (Block.part data27_9 0 857))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 1239 2585 (by decide +kernel)) (Block.ok.part holds27_9 0 857 (by decide +kernel)))

theorem holds26_12 : Block.ok 16 data26_12 :=
  Block.pass (b := (Block.add (Block.part data27_7 1830 1993) (Block.part data27_8 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 1830 1993 (by decide +kernel)) (Block.ok.part holds27_8 0 1239 (by decide +kernel)))

theorem holds26_11 : Block.ok 16 data26_11 :=
  Block.pass (b := (Block.add (Block.part data27_6 2930 894) (Block.part data27_7 0 1830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_6 2930 894 (by decide +kernel)) (Block.ok.part holds27_7 0 1830 (by decide +kernel)))

theorem holds26_10 : Block.ok 16 data26_10 :=
  Block.pass (b := (Block.part data27_6 486 2444)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_6 486 2444 (by decide +kernel))

theorem holds26_9 : Block.ok 16 data26_9 :=
  Block.pass (b := (Block.add (Block.part data27_5 2281 1543) (Block.part data27_6 0 486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 2281 1543 (by decide +kernel)) (Block.ok.part holds27_6 0 486 (by decide +kernel)))

theorem holds26_8 : Block.ok 16 data26_8 :=
  Block.pass (b := (Block.add (Block.part data27_4 3815 9) (Block.part data27_5 0 2281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 3815 9 (by decide +kernel)) (Block.ok.part holds27_5 0 2281 (by decide +kernel)))

theorem holds26_7 : Block.ok 16 data26_7 :=
  Block.pass (b := (Block.part data27_4 1309 2506)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_4 1309 2506 (by decide +kernel))

theorem holds26_6 : Block.ok 16 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_3 2667 1156) (Block.part data27_4 0 1309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_3 2667 1156 (by decide +kernel)) (Block.ok.part holds27_4 0 1309 (by decide +kernel)))

theorem holds26_5 : Block.ok 16 data26_5 :=
  Block.pass (b := (Block.part data27_3 445 2222)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_3 445 2222 (by decide +kernel))

theorem holds26_4 : Block.ok 16 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_2 1704 2120) (Block.part data27_3 0 445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 1704 2120 (by decide +kernel)) (Block.ok.part holds27_3 0 445 (by decide +kernel)))

theorem holds26_3 : Block.ok 16 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_1 2893 931) (Block.part data27_2 0 1704))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 2893 931 (by decide +kernel)) (Block.ok.part holds27_2 0 1704 (by decide +kernel)))

theorem holds26_2 : Block.ok 16 data26_2 :=
  Block.pass (b := (Block.part data27_1 451 2442)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_1 451 2442 (by decide +kernel))

theorem holds26_1 : Block.ok 16 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_0 1956 1867) (Block.part data27_1 0 451))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_0 1956 1867 (by decide +kernel)) (Block.ok.part holds27_1 0 451 (by decide +kernel)))

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := (Block.part data27_0 0 1956)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_0 0 1956 (by decide +kernel))
