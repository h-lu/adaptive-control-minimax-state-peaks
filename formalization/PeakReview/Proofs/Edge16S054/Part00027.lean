module

public import PeakReview.Proofs.Edge16S054.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,734 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S054
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds24_0 : Block.ok 16 data24_0 :=
  Block.pass (b := (Block.part data25_0 0 3053)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds25_0 0 3053 (by decide +kernel))

theorem holds23_28 : Block.ok 16 data23_28 :=
  Block.pass (b := (Block.part data24_26 302 3641)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_26 302 3641 (by decide +kernel))

theorem holds23_27 : Block.ok 16 data23_27 :=
  Block.pass (b := (Block.add (Block.part data24_25 307 3636) (Block.part data24_26 0 302))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_25 307 3636 (by decide +kernel)) (Block.ok.part holds24_26 0 302 (by decide +kernel)))

theorem holds23_26 : Block.ok 16 data23_26 :=
  Block.pass (b := (Block.add (Block.part data24_24 63 3879) (Block.part data24_25 0 307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_24 63 3879 (by decide +kernel)) (Block.ok.part holds24_25 0 307 (by decide +kernel)))

theorem holds23_25 : Block.ok 16 data23_25 :=
  Block.pass (b := (Block.add (Block.part data24_22 3725 217) (Block.add data24_23 (Block.part data24_24 0 63)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_22 3725 217 (by decide +kernel)) (Block.ok.add holds24_23 (Block.ok.part holds24_24 0 63 (by decide +kernel))))

theorem holds23_24 : Block.ok 16 data23_24 :=
  Block.pass (b := (Block.add (Block.part data24_21 3500 443) (Block.part data24_22 0 3725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_21 3500 443 (by decide +kernel)) (Block.ok.part holds24_22 0 3725 (by decide +kernel)))

theorem holds23_23 : Block.ok 16 data23_23 :=
  Block.pass (b := (Block.add (Block.part data24_20 3353 590) (Block.part data24_21 0 3500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_20 3353 590 (by decide +kernel)) (Block.ok.part holds24_21 0 3500 (by decide +kernel)))

theorem holds23_22 : Block.ok 16 data23_22 :=
  Block.pass (b := (Block.add (Block.part data24_19 3312 630) (Block.part data24_20 0 3353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_19 3312 630 (by decide +kernel)) (Block.ok.part holds24_20 0 3353 (by decide +kernel)))

theorem holds23_21 : Block.ok 16 data23_21 :=
  Block.pass (b := (Block.add (Block.part data24_18 3311 632) (Block.part data24_19 0 3312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_18 3311 632 (by decide +kernel)) (Block.ok.part holds24_19 0 3312 (by decide +kernel)))

theorem holds23_20 : Block.ok 16 data23_20 :=
  Block.pass (b := (Block.add (Block.part data24_17 3508 434) (Block.part data24_18 0 3311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_17 3508 434 (by decide +kernel)) (Block.ok.part holds24_18 0 3311 (by decide +kernel)))

theorem holds23_19 : Block.ok 16 data23_19 :=
  Block.pass (b := (Block.add (Block.part data24_16 3755 188) (Block.part data24_17 0 3508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_16 3755 188 (by decide +kernel)) (Block.ok.part holds24_17 0 3508 (by decide +kernel)))

theorem holds23_18 : Block.ok 16 data23_18 :=
  Block.pass (b := (Block.add (Block.part data24_15 3910 33) (Block.part data24_16 0 3755))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_15 3910 33 (by decide +kernel)) (Block.ok.part holds24_16 0 3755 (by decide +kernel)))

theorem holds23_17 : Block.ok 16 data23_17 :=
  Block.pass (b := (Block.part data24_15 22 3888)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_15 22 3888 (by decide +kernel))

theorem holds23_16 : Block.ok 16 data23_16 :=
  Block.pass (b := (Block.add (Block.part data24_14 112 3830) (Block.part data24_15 0 22))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_14 112 3830 (by decide +kernel)) (Block.ok.part holds24_15 0 22 (by decide +kernel)))

theorem holds23_15 : Block.ok 16 data23_15 :=
  Block.pass (b := (Block.add (Block.part data24_13 299 3644) (Block.part data24_14 0 112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_13 299 3644 (by decide +kernel)) (Block.ok.part holds24_14 0 112 (by decide +kernel)))

theorem holds23_14 : Block.ok 16 data23_14 :=
  Block.pass (b := (Block.add (Block.part data24_12 462 3480) (Block.part data24_13 0 299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_12 462 3480 (by decide +kernel)) (Block.ok.part holds24_13 0 299 (by decide +kernel)))

theorem holds23_13 : Block.ok 16 data23_13 :=
  Block.pass (b := (Block.add (Block.part data24_11 759 3184) (Block.part data24_12 0 462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_11 759 3184 (by decide +kernel)) (Block.ok.part holds24_12 0 462 (by decide +kernel)))

theorem holds23_12 : Block.ok 16 data23_12 :=
  Block.pass (b := (Block.add (Block.part data24_10 1072 2871) (Block.part data24_11 0 759))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_10 1072 2871 (by decide +kernel)) (Block.ok.part holds24_11 0 759 (by decide +kernel)))

theorem holds23_11 : Block.ok 16 data23_11 :=
  Block.pass (b := (Block.add (Block.part data24_9 1246 2696) (Block.part data24_10 0 1072))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 1246 2696 (by decide +kernel)) (Block.ok.part holds24_10 0 1072 (by decide +kernel)))

theorem holds23_10 : Block.ok 16 data23_10 :=
  Block.pass (b := (Block.add (Block.part data24_8 1596 2347) (Block.part data24_9 0 1246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 1596 2347 (by decide +kernel)) (Block.ok.part holds24_9 0 1246 (by decide +kernel)))

theorem holds23_9 : Block.ok 16 data23_9 :=
  Block.pass (b := (Block.add (Block.part data24_7 1934 2008) (Block.part data24_8 0 1596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_7 1934 2008 (by decide +kernel)) (Block.ok.part holds24_8 0 1596 (by decide +kernel)))

theorem holds23_8 : Block.ok 16 data23_8 :=
  Block.pass (b := (Block.add (Block.part data24_6 2179 1764) (Block.part data24_7 0 1934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 2179 1764 (by decide +kernel)) (Block.ok.part holds24_7 0 1934 (by decide +kernel)))

theorem holds23_7 : Block.ok 16 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_5 2471 1472) (Block.part data24_6 0 2179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 2471 1472 (by decide +kernel)) (Block.ok.part holds24_6 0 2179 (by decide +kernel)))

theorem holds23_6 : Block.ok 16 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_4 2830 1112) (Block.part data24_5 0 2471))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 2830 1112 (by decide +kernel)) (Block.ok.part holds24_5 0 2471 (by decide +kernel)))

theorem holds23_5 : Block.ok 16 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_3 3150 793) (Block.part data24_4 0 2830))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_3 3150 793 (by decide +kernel)) (Block.ok.part holds24_4 0 2830 (by decide +kernel)))

theorem holds23_4 : Block.ok 16 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_2 3744 198) (Block.part data24_3 0 3150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 3744 198 (by decide +kernel)) (Block.ok.part holds24_3 0 3150 (by decide +kernel)))

theorem holds23_3 : Block.ok 16 data23_3 :=
  Block.pass (b := (Block.part data24_2 692 3052)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_2 692 3052 (by decide +kernel))

theorem holds23_2 : Block.ok 16 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_1 1695 2248) (Block.part data24_2 0 692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1695 2248 (by decide +kernel)) (Block.ok.part holds24_2 0 692 (by decide +kernel)))

theorem holds23_1 : Block.ok 16 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_0 2775 1167) (Block.part data24_1 0 1695))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_0 2775 1167 (by decide +kernel)) (Block.ok.part holds24_1 0 1695 (by decide +kernel)))

theorem holds23_0 : Block.ok 16 data23_0 :=
  Block.pass (b := (Block.part data24_0 0 2775)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds24_0 0 2775 (by decide +kernel))

theorem holds22_33 : Block.ok 16 data22_33 :=
  Block.pass (b := (Block.part data23_28 898 3100)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_28 898 3100 (by decide +kernel))

theorem holds22_32 : Block.ok 16 data22_32 :=
  Block.pass (b := (Block.add (Block.part data23_27 1464 2534) (Block.part data23_28 0 898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_27 1464 2534 (by decide +kernel)) (Block.ok.part holds23_28 0 898 (by decide +kernel)))

theorem holds22_31 : Block.ok 16 data22_31 :=
  Block.pass (b := (Block.add (Block.part data23_26 1856 2142) (Block.part data23_27 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_26 1856 2142 (by decide +kernel)) (Block.ok.part holds23_27 0 1464 (by decide +kernel)))

theorem holds22_30 : Block.ok 16 data22_30 :=
  Block.pass (b := (Block.add (Block.part data23_25 2401 1597) (Block.part data23_26 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_25 2401 1597 (by decide +kernel)) (Block.ok.part holds23_26 0 1856 (by decide +kernel)))

theorem holds22_29 : Block.ok 16 data22_29 :=
  Block.pass (b := (Block.add (Block.part data23_24 2893 1105) (Block.part data23_25 0 2401))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_24 2893 1105 (by decide +kernel)) (Block.ok.part holds23_25 0 2401 (by decide +kernel)))

theorem holds22_28 : Block.ok 16 data22_28 :=
  Block.pass (b := (Block.add (Block.part data23_23 3223 774) (Block.part data23_24 0 2893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_23 3223 774 (by decide +kernel)) (Block.ok.part holds23_24 0 2893 (by decide +kernel)))

theorem holds22_27 : Block.ok 16 data22_27 :=
  Block.pass (b := (Block.add (Block.part data23_22 3501 497) (Block.part data23_23 0 3223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_22 3501 497 (by decide +kernel)) (Block.ok.part holds23_23 0 3223 (by decide +kernel)))

theorem holds22_26 : Block.ok 16 data22_26 :=
  Block.pass (b := (Block.add (Block.part data23_21 3768 230) (Block.part data23_22 0 3501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_21 3768 230 (by decide +kernel)) (Block.ok.part holds23_22 0 3501 (by decide +kernel)))

theorem holds22_25 : Block.ok 16 data22_25 :=
  Block.pass (b := (Block.part data23_21 45 3723)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds23_21 45 3723 (by decide +kernel))

theorem holds22_24 : Block.ok 16 data22_24 :=
  Block.pass (b := (Block.add (Block.part data23_20 293 3705) (Block.part data23_21 0 45))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_20 293 3705 (by decide +kernel)) (Block.ok.part holds23_21 0 45 (by decide +kernel)))

theorem holds22_23 : Block.ok 16 data22_23 :=
  Block.pass (b := (Block.add (Block.part data23_19 628 3370) (Block.part data23_20 0 293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_19 628 3370 (by decide +kernel)) (Block.ok.part holds23_20 0 293 (by decide +kernel)))

theorem holds22_22 : Block.ok 16 data22_22 :=
  Block.pass (b := (Block.add (Block.part data23_18 1053 2945) (Block.part data23_19 0 628))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds23_18 1053 2945 (by decide +kernel)) (Block.ok.part holds23_19 0 628 (by decide +kernel)))
