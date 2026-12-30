module

public import PeakReview.Proofs.Edge16S081.Part00083

/-! Terminal root 16. The kernel checks every transition on 160,263 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_23 2684 1306) data16_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 2684 1306 (by decide +kernel)) holds16_24)

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_22 1181 2809) (Block.part data16_23 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_22 1181 2809 (by decide +kernel)) (Block.ok.part holds16_23 0 2684 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_20 3694 296) (Block.add data16_21 (Block.part data16_22 0 1181)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 3694 296 (by decide +kernel)) (Block.ok.add holds16_21 (Block.ok.part holds16_22 0 1181 (by decide +kernel))))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_19 2166 1824) (Block.part data16_20 0 3694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_19 2166 1824 (by decide +kernel)) (Block.ok.part holds16_20 0 3694 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_18 699 3291) (Block.part data16_19 0 2166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 699 3291 (by decide +kernel)) (Block.ok.part holds16_19 0 2166 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_16 3204 786) (Block.add data16_17 (Block.part data16_18 0 699)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 3204 786 (by decide +kernel)) (Block.ok.add holds16_17 (Block.ok.part holds16_18 0 699 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 1958 2032) (Block.part data16_16 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 1958 2032 (by decide +kernel)) (Block.ok.part holds16_16 0 3204 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_14 547 3443) (Block.part data16_15 0 1958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 547 3443 (by decide +kernel)) (Block.ok.part holds16_15 0 1958 (by decide +kernel)))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_12 3174 816) (Block.add data16_13 (Block.part data16_14 0 547)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 3174 816 (by decide +kernel)) (Block.ok.add holds16_13 (Block.ok.part holds16_14 0 547 (by decide +kernel))))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 1694 2296) (Block.part data16_12 0 3174))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1694 2296 (by decide +kernel)) (Block.ok.part holds16_12 0 3174 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 521 3469) (Block.part data16_11 0 1694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 521 3469 (by decide +kernel)) (Block.ok.part holds16_11 0 1694 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 3430 560) (Block.add data16_9 (Block.part data16_10 0 521)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3430 560 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 521 (by decide +kernel))))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 2423 1567) (Block.part data16_8 0 3430))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 2423 1567 (by decide +kernel)) (Block.ok.part holds16_8 0 3430 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 1448 2542) (Block.part data16_7 0 2423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 1448 2542 (by decide +kernel)) (Block.ok.part holds16_7 0 2423 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 303 3687) (Block.part data16_6 0 1448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 303 3687 (by decide +kernel)) (Block.ok.part holds16_6 0 1448 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3236 754) (Block.add data16_4 (Block.part data16_5 0 303)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3236 754 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 303 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2267 1723) (Block.part data16_3 0 3236))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2267 1723 (by decide +kernel)) (Block.ok.part holds16_3 0 3236 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1222 2768) (Block.part data16_2 0 2267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1222 2768 (by decide +kernel)) (Block.ok.part holds16_2 0 2267 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1222 (by decide +kernel)))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_17 2516 1350) data15_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 2516 1350 (by decide +kernel)) holds15_18)

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 1077 2789) (Block.part data15_17 0 2516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 1077 2789 (by decide +kernel)) (Block.ok.part holds15_17 0 2516 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_14 3482 384) (Block.add data15_15 (Block.part data15_16 0 1077)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 3482 384 (by decide +kernel)) (Block.ok.add holds15_15 (Block.ok.part holds15_16 0 1077 (by decide +kernel))))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 2117 1749) (Block.part data15_14 0 3482))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 2117 1749 (by decide +kernel)) (Block.ok.part holds15_14 0 3482 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 770 3096) (Block.part data15_13 0 2117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 770 3096 (by decide +kernel)) (Block.ok.part holds15_13 0 2117 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_10 3223 643) (Block.add data15_11 (Block.part data15_12 0 770)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_10 3223 643 (by decide +kernel)) (Block.ok.add holds15_11 (Block.ok.part holds15_12 0 770 (by decide +kernel))))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 1733 2133) (Block.part data15_10 0 3223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 1733 2133 (by decide +kernel)) (Block.ok.part holds15_10 0 3223 (by decide +kernel)))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 357 3509) (Block.part data15_9 0 1733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 357 3509 (by decide +kernel)) (Block.ok.part holds15_9 0 1733 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 2863 1003) (Block.add data15_7 (Block.part data15_8 0 357)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2863 1003 (by decide +kernel)) (Block.ok.add holds15_7 (Block.ok.part holds15_8 0 357 (by decide +kernel))))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 1525 2341) (Block.part data15_6 0 2863))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 1525 2341 (by decide +kernel)) (Block.ok.part holds15_6 0 2863 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 164 3702) (Block.part data15_5 0 1525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 164 3702 (by decide +kernel)) (Block.ok.part holds15_5 0 1525 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2697 1169) (Block.add data15_3 (Block.part data15_4 0 164)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2697 1169 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 164 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1403 2463) (Block.part data15_2 0 2697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1403 2463 (by decide +kernel)) (Block.ok.part holds15_2 0 2697 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1403 (by decide +kernel)))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_12 3073 766) data14_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 3073 766 (by decide +kernel)) holds14_13)

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_11 2161 1678) (Block.part data14_12 0 3073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_11 2161 1678 (by decide +kernel)) (Block.ok.part holds14_12 0 3073 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 1297 2542) (Block.part data14_11 0 2161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 1297 2542 (by decide +kernel)) (Block.ok.part holds14_11 0 2161 (by decide +kernel)))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 210 3629) (Block.part data14_10 0 1297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 210 3629 (by decide +kernel)) (Block.ok.part holds14_10 0 1297 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_7 2961 878) (Block.add data14_8 (Block.part data14_9 0 210)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_7 2961 878 (by decide +kernel)) (Block.ok.add holds14_8 (Block.ok.part holds14_9 0 210 (by decide +kernel))))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 1868 1971) (Block.part data14_7 0 2961))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 1868 1971 (by decide +kernel)) (Block.ok.part holds14_7 0 2961 (by decide +kernel)))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 676 3163) (Block.part data14_6 0 1868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 676 3163 (by decide +kernel)) (Block.ok.part holds14_6 0 1868 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3375 464) (Block.add data14_4 (Block.part data14_5 0 676)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3375 464 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 676 (by decide +kernel))))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2271 1568) (Block.part data14_3 0 3375))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2271 1568 (by decide +kernel)) (Block.ok.part holds14_3 0 3375 (by decide +kernel)))
