module

public import PeakReview.Proofs.Edge16S081.Part00076

/-! Terminal root 16. The kernel checks every transition on 166,840 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S081
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_16 : Block.ok 16 data17_16 :=
  Block.pass (b := (Block.add (Block.part data18_19 1334 2657) (Block.part data18_20 0 2204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_19 1334 2657 (by decide +kernel)) (Block.ok.part holds18_20 0 2204 (by decide +kernel)))

theorem holds17_15 : Block.ok 16 data17_15 :=
  Block.pass (b := (Block.add (Block.part data18_18 402 3588) (Block.part data18_19 0 1334))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_18 402 3588 (by decide +kernel)) (Block.ok.part holds18_19 0 1334 (by decide +kernel)))

theorem holds17_14 : Block.ok 16 data17_14 :=
  Block.pass (b := (Block.add (Block.part data18_16 3480 510) (Block.add data18_17 (Block.part data18_18 0 402)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_16 3480 510 (by decide +kernel)) (Block.ok.add holds18_17 (Block.ok.part holds18_18 0 402 (by decide +kernel))))

theorem holds17_13 : Block.ok 16 data17_13 :=
  Block.pass (b := (Block.add (Block.part data18_15 2588 1403) (Block.part data18_16 0 3480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_15 2588 1403 (by decide +kernel)) (Block.ok.part holds18_16 0 3480 (by decide +kernel)))

theorem holds17_12 : Block.ok 16 data17_12 :=
  Block.pass (b := (Block.add (Block.part data18_14 1768 2222) (Block.part data18_15 0 2588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_14 1768 2222 (by decide +kernel)) (Block.ok.part holds18_15 0 2588 (by decide +kernel)))

theorem holds17_11 : Block.ok 16 data17_11 :=
  Block.pass (b := (Block.add (Block.part data18_13 966 3024) (Block.part data18_14 0 1768))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_13 966 3024 (by decide +kernel)) (Block.ok.part holds18_14 0 1768 (by decide +kernel)))

theorem holds17_10 : Block.ok 16 data17_10 :=
  Block.pass (b := (Block.add (Block.part data18_12 202 3789) (Block.part data18_13 0 966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_12 202 3789 (by decide +kernel)) (Block.ok.part holds18_13 0 966 (by decide +kernel)))

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 3383 608) (Block.add data18_11 (Block.part data18_12 0 202)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 3383 608 (by decide +kernel)) (Block.ok.add holds18_11 (Block.ok.part holds18_12 0 202 (by decide +kernel))))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 2568 1422) (Block.part data18_10 0 3383))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 2568 1422 (by decide +kernel)) (Block.ok.part holds18_10 0 3383 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 1870 2121) (Block.part data18_9 0 2568))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 1870 2121 (by decide +kernel)) (Block.ok.part holds18_9 0 2568 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 1057 2933) (Block.part data18_8 0 1870))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 1057 2933 (by decide +kernel)) (Block.ok.part holds18_8 0 1870 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_6 149 3842) (Block.part data18_7 0 1057))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_6 149 3842 (by decide +kernel)) (Block.ok.part holds18_7 0 1057 (by decide +kernel)))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 3360 631) (Block.add data18_5 (Block.part data18_6 0 149)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 3360 631 (by decide +kernel)) (Block.ok.add holds18_5 (Block.ok.part holds18_6 0 149 (by decide +kernel))))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2631 1359) (Block.part data18_4 0 3360))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2631 1359 (by decide +kernel)) (Block.ok.part holds18_4 0 3360 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1865 2126) (Block.part data18_3 0 2631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1865 2126 (by decide +kernel)) (Block.ok.part holds18_3 0 2631 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 1009 2981) (Block.part data18_2 0 1865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 1009 2981 (by decide +kernel)) (Block.ok.part holds18_2 0 1865 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 1009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 1009 (by decide +kernel)))

theorem holds16_24 : Block.ok 16 data16_24 :=
  Block.pass (b := (Block.add (Block.part data17_31 2628 1318) data17_32)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_31 2628 1318 (by decide +kernel)) holds17_32)

theorem holds16_23 : Block.ok 16 data16_23 :=
  Block.pass (b := (Block.add (Block.part data17_30 1131 2816) (Block.part data17_31 0 2628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_30 1131 2816 (by decide +kernel)) (Block.ok.part holds17_31 0 2628 (by decide +kernel)))

theorem holds16_22 : Block.ok 16 data16_22 :=
  Block.pass (b := (Block.add (Block.part data17_28 3607 340) (Block.add data17_29 (Block.part data17_30 0 1131)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_28 3607 340 (by decide +kernel)) (Block.ok.add holds17_29 (Block.ok.part holds17_30 0 1131 (by decide +kernel))))

theorem holds16_21 : Block.ok 16 data16_21 :=
  Block.pass (b := (Block.add (Block.part data17_27 2075 1871) (Block.part data17_28 0 3607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_27 2075 1871 (by decide +kernel)) (Block.ok.part holds17_28 0 3607 (by decide +kernel)))

theorem holds16_20 : Block.ok 16 data16_20 :=
  Block.pass (b := (Block.add (Block.part data17_26 505 3441) (Block.part data17_27 0 2075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_26 505 3441 (by decide +kernel)) (Block.ok.part holds17_27 0 2075 (by decide +kernel)))

theorem holds16_19 : Block.ok 16 data16_19 :=
  Block.pass (b := (Block.add (Block.part data17_24 2921 1025) (Block.add data17_25 (Block.part data17_26 0 505)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_24 2921 1025 (by decide +kernel)) (Block.ok.add holds17_25 (Block.ok.part holds17_26 0 505 (by decide +kernel))))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_23 1437 2510) (Block.part data17_24 0 2921))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_23 1437 2510 (by decide +kernel)) (Block.ok.part holds17_24 0 2921 (by decide +kernel)))

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_22 24 3922) (Block.part data17_23 0 1437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_22 24 3922 (by decide +kernel)) (Block.ok.part holds17_23 0 1437 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_20 2684 1262) (Block.add data17_21 (Block.part data17_22 0 24)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 2684 1262 (by decide +kernel)) (Block.ok.add holds17_21 (Block.ok.part holds17_22 0 24 (by decide +kernel))))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_19 1202 2744) (Block.part data17_20 0 2684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1202 2744 (by decide +kernel)) (Block.ok.part holds17_20 0 2684 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_17 3684 262) (Block.add data17_18 (Block.part data17_19 0 1202)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_17 3684 262 (by decide +kernel)) (Block.ok.add holds17_18 (Block.ok.part holds17_19 0 1202 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_16 2434 1513) (Block.part data17_17 0 3684))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 2434 1513 (by decide +kernel)) (Block.ok.part holds17_17 0 3684 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_15 1117 2829) (Block.part data17_16 0 2434))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 1117 2829 (by decide +kernel)) (Block.ok.part holds17_16 0 2434 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 3715 231) (Block.add data17_14 (Block.part data17_15 0 1117)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 3715 231 (by decide +kernel)) (Block.ok.add holds17_14 (Block.ok.part holds17_15 0 1117 (by decide +kernel))))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 2593 1353) (Block.part data17_13 0 3715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 2593 1353 (by decide +kernel)) (Block.ok.part holds17_13 0 3715 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_11 1473 2474) (Block.part data17_12 0 2593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_11 1473 2474 (by decide +kernel)) (Block.ok.part holds17_12 0 2593 (by decide +kernel)))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_10 419 3527) (Block.part data17_11 0 1473))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 419 3527 (by decide +kernel)) (Block.ok.part holds17_11 0 1473 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 3313 633) (Block.add data17_9 (Block.part data17_10 0 419)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 3313 633 (by decide +kernel)) (Block.ok.add holds17_9 (Block.ok.part holds17_10 0 419 (by decide +kernel))))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 2262 1685) (Block.part data17_8 0 3313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 2262 1685 (by decide +kernel)) (Block.ok.part holds17_8 0 3313 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 1281 2665) (Block.part data17_7 0 2262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 1281 2665 (by decide +kernel)) (Block.ok.part holds17_7 0 2262 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_5 374 3572) (Block.part data17_6 0 1281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 374 3572 (by decide +kernel)) (Block.ok.part holds17_6 0 1281 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 3388 558) (Block.add data17_4 (Block.part data17_5 0 374)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3388 558 (by decide +kernel)) (Block.ok.add holds17_4 (Block.ok.part holds17_5 0 374 (by decide +kernel))))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 2392 1555) (Block.part data17_3 0 3388))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 2392 1555 (by decide +kernel)) (Block.ok.part holds17_3 0 3388 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 1262 2684) (Block.part data17_2 0 2392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 1262 2684 (by decide +kernel)) (Block.ok.part holds17_2 0 2392 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 1262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 1262 (by decide +kernel)))
