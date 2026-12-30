module

public import PeakReview.Proofs.Edge16S092.Part00069

/-! Terminal root 16. The kernel checks every transition on 166,529 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S092
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_29 : Block.ok 16 data17_29 :=
  Block.pass (b := (Block.add (Block.part data18_34 1149 2829) (Block.part data18_35 0 2264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_34 1149 2829 (by decide +kernel)) (Block.ok.part holds18_35 0 2264 (by decide +kernel)))

theorem holds17_28 : Block.ok 16 data17_28 :=
  Block.pass (b := (Block.add (Block.part data18_32 3858 120) (Block.add data18_33 (Block.part data18_34 0 1149)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_32 3858 120 (by decide +kernel)) (Block.ok.add holds18_33 (Block.ok.part holds18_34 0 1149 (by decide +kernel))))

theorem holds17_27 : Block.ok 16 data17_27 :=
  Block.pass (b := (Block.add (Block.part data18_31 2922 1056) (Block.part data18_32 0 3858))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_31 2922 1056 (by decide +kernel)) (Block.ok.part holds18_32 0 3858 (by decide +kernel)))

theorem holds17_26 : Block.ok 16 data17_26 :=
  Block.pass (b := (Block.add (Block.part data18_30 1829 2148) (Block.part data18_31 0 2922))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_30 1829 2148 (by decide +kernel)) (Block.ok.part holds18_31 0 2922 (by decide +kernel)))

theorem holds17_25 : Block.ok 16 data17_25 :=
  Block.pass (b := (Block.add (Block.part data18_29 645 3333) (Block.part data18_30 0 1829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_29 645 3333 (by decide +kernel)) (Block.ok.part holds18_30 0 1829 (by decide +kernel)))

theorem holds17_24 : Block.ok 16 data17_24 :=
  Block.pass (b := (Block.add (Block.part data18_27 3340 638) (Block.add data18_28 (Block.part data18_29 0 645)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_27 3340 638 (by decide +kernel)) (Block.ok.add holds18_28 (Block.ok.part holds18_29 0 645 (by decide +kernel))))

theorem holds17_23 : Block.ok 16 data17_23 :=
  Block.pass (b := (Block.add (Block.part data18_26 2173 1805) (Block.part data18_27 0 3340))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_26 2173 1805 (by decide +kernel)) (Block.ok.part holds18_27 0 3340 (by decide +kernel)))

theorem holds17_22 : Block.ok 16 data17_22 :=
  Block.pass (b := (Block.add (Block.part data18_25 993 2985) (Block.part data18_26 0 2173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_25 993 2985 (by decide +kernel)) (Block.ok.part holds18_26 0 2173 (by decide +kernel)))

theorem holds17_21 : Block.ok 16 data17_21 :=
  Block.pass (b := (Block.add (Block.part data18_24 76 3902) (Block.part data18_25 0 993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_24 76 3902 (by decide +kernel)) (Block.ok.part holds18_25 0 993 (by decide +kernel)))

theorem holds17_20 : Block.ok 16 data17_20 :=
  Block.pass (b := (Block.add (Block.part data18_22 3082 896) (Block.add data18_23 (Block.part data18_24 0 76)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_22 3082 896 (by decide +kernel)) (Block.ok.add holds18_23 (Block.ok.part holds18_24 0 76 (by decide +kernel))))

theorem holds17_19 : Block.ok 16 data17_19 :=
  Block.pass (b := (Block.add (Block.part data18_21 2269 1709) (Block.part data18_22 0 3082))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_21 2269 1709 (by decide +kernel)) (Block.ok.part holds18_22 0 3082 (by decide +kernel)))

theorem holds17_18 : Block.ok 16 data17_18 :=
  Block.pass (b := (Block.add (Block.part data18_20 1334 2644) (Block.part data18_21 0 2269))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_20 1334 2644 (by decide +kernel)) (Block.ok.part holds18_21 0 2269 (by decide +kernel)))

theorem holds17_17 : Block.ok 16 data17_17 :=
  Block.pass (b := (Block.add (Block.part data18_19 300 3678) (Block.part data18_20 0 1334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 300 3678 (by decide +kernel)) (Block.ok.part holds18_20 0 1334 (by decide +kernel)))

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_17 3338 640) (Block.add data18_18 (Block.part data18_19 0 300)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_17 3338 640 (by decide +kernel)) (Block.ok.add holds18_18 (Block.ok.part holds18_19 0 300 (by decide +kernel))))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_16 2545 1433) (Block.part data18_17 0 3338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 2545 1433 (by decide +kernel)) (Block.ok.part holds18_17 0 3338 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_15 1670 2307) (Block.part data18_16 0 2545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 1670 2307 (by decide +kernel)) (Block.ok.part holds18_16 0 2545 (by decide +kernel)))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_14 989 2989) (Block.part data18_15 0 1670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 989 2989 (by decide +kernel)) (Block.ok.part holds18_15 0 1670 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_13 145 3833) (Block.part data18_14 0 989))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 145 3833 (by decide +kernel)) (Block.ok.part holds18_14 0 989 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_11 3357 621) (Block.add data18_12 (Block.part data18_13 0 145)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_11 3357 621 (by decide +kernel)) (Block.ok.add holds18_12 (Block.ok.part holds18_13 0 145 (by decide +kernel))))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_10 2620 1358) (Block.part data18_11 0 3357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 2620 1358 (by decide +kernel)) (Block.ok.part holds18_11 0 3357 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_9 2153 1825) (Block.part data18_10 0 2620))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2153 1825 (by decide +kernel)) (Block.ok.part holds18_10 0 2620 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_8 1797 2181) (Block.part data18_9 0 2153))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 1797 2181 (by decide +kernel)) (Block.ok.part holds18_9 0 2153 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_7 1396 2582) (Block.part data18_8 0 1797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1396 2582 (by decide +kernel)) (Block.ok.part holds18_8 0 1797 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_6 897 3081) (Block.part data18_7 0 1396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 897 3081 (by decide +kernel)) (Block.ok.part holds18_7 0 1396 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 715 3263) (Block.part data18_6 0 897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 715 3263 (by decide +kernel)) (Block.ok.part holds18_6 0 897 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 584 3394) (Block.part data18_5 0 715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 584 3394 (by decide +kernel)) (Block.ok.part holds18_5 0 715 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 396 3582) (Block.part data18_4 0 584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 396 3582 (by decide +kernel)) (Block.ok.part holds18_4 0 584 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 173 3805) (Block.part data18_3 0 396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 173 3805 (by decide +kernel)) (Block.ok.part holds18_3 0 396 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 108 3870) (Block.part data18_2 0 173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 108 3870 (by decide +kernel)) (Block.ok.part holds18_2 0 173 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 108))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 108 (by decide +kernel)))

theorem holds16_27 : Block.ok 16 data16_27 :=
  Block.pass (b := (Block.add (Block.part data17_36 2306 1637) data17_37)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_36 2306 1637 (by decide +kernel)) holds17_37)

theorem holds16_26 : Block.ok 16 data16_26 :=
  Block.pass (b := (Block.add (Block.part data17_35 646 3297) (Block.part data17_36 0 2306))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_35 646 3297 (by decide +kernel)) (Block.ok.part holds17_36 0 2306 (by decide +kernel)))

theorem holds16_25 : Block.ok 16 data16_25 :=
  Block.pass (b := (Block.add (Block.part data17_33 2770 1173) (Block.add data17_34 (Block.part data17_35 0 646)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_33 2770 1173 (by decide +kernel)) (Block.ok.add holds17_34 (Block.ok.part holds17_35 0 646 (by decide +kernel))))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_32 1035 2908) (Block.part data17_33 0 2770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_32 1035 2908 (by decide +kernel)) (Block.ok.part holds17_33 0 2770 (by decide +kernel)))

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_30 3262 680) (Block.add data17_31 (Block.part data17_32 0 1035)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 3262 680 (by decide +kernel)) (Block.ok.add holds17_31 (Block.ok.part holds17_32 0 1035 (by decide +kernel))))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_29 1537 2406) (Block.part data17_30 0 3262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_29 1537 2406 (by decide +kernel)) (Block.ok.part holds17_30 0 3262 (by decide +kernel)))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 3806 137) (Block.add data17_28 (Block.part data17_29 0 1537)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 3806 137 (by decide +kernel)) (Block.ok.add holds17_28 (Block.ok.part holds17_29 0 1537 (by decide +kernel))))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_26 2233 1710) (Block.part data17_27 0 3806))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 2233 1710 (by decide +kernel)) (Block.ok.part holds17_27 0 3806 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_25 614 3329) (Block.part data17_26 0 2233))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_25 614 3329 (by decide +kernel)) (Block.ok.part holds17_26 0 2233 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 3081 862) (Block.add data17_24 (Block.part data17_25 0 614)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 3081 862 (by decide +kernel)) (Block.ok.add holds17_24 (Block.ok.part holds17_25 0 614 (by decide +kernel))))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 1511 2431) (Block.part data17_23 0 3081))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 1511 2431 (by decide +kernel)) (Block.ok.part holds17_23 0 3081 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_21 112 3831) (Block.part data17_22 0 1511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 112 3831 (by decide +kernel)) (Block.ok.part holds17_22 0 1511 (by decide +kernel)))
