module

public import PeakReview.Proofs.Edge16S074.Part00027

/-! Terminal root 16. The kernel checks every transition on 167,389 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S074
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds17_9 : Block.ok 16 data17_9 :=
  Block.pass (b := (Block.add (Block.part data18_10 1411 2501) (Block.part data18_11 0 1771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_10 1411 2501 (by decide +kernel)) (Block.ok.part holds18_11 0 1771 (by decide +kernel)))

theorem holds17_8 : Block.ok 16 data17_8 :=
  Block.pass (b := (Block.add (Block.part data18_9 951 2960) (Block.part data18_10 0 1411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_9 951 2960 (by decide +kernel)) (Block.ok.part holds18_10 0 1411 (by decide +kernel)))

theorem holds17_7 : Block.ok 16 data17_7 :=
  Block.pass (b := (Block.add (Block.part data18_8 480 3432) (Block.part data18_9 0 951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_8 480 3432 (by decide +kernel)) (Block.ok.part holds18_9 0 951 (by decide +kernel)))

theorem holds17_6 : Block.ok 16 data17_6 :=
  Block.pass (b := (Block.add (Block.part data18_7 51 3860) (Block.part data18_8 0 480))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_7 51 3860 (by decide +kernel)) (Block.ok.part holds18_8 0 480 (by decide +kernel)))

theorem holds17_5 : Block.ok 16 data17_5 :=
  Block.pass (b := (Block.add (Block.part data18_5 3424 487) (Block.add data18_6 (Block.part data18_7 0 51)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_5 3424 487 (by decide +kernel)) (Block.ok.add holds18_6 (Block.ok.part holds18_7 0 51 (by decide +kernel))))

theorem holds17_4 : Block.ok 16 data17_4 :=
  Block.pass (b := (Block.add (Block.part data18_4 2856 1056) (Block.part data18_5 0 3424))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_4 2856 1056 (by decide +kernel)) (Block.ok.part holds18_5 0 3424 (by decide +kernel)))

theorem holds17_3 : Block.ok 16 data17_3 :=
  Block.pass (b := (Block.add (Block.part data18_3 2151 1760) (Block.part data18_4 0 2856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_3 2151 1760 (by decide +kernel)) (Block.ok.part holds18_4 0 2856 (by decide +kernel)))

theorem holds17_2 : Block.ok 16 data17_2 :=
  Block.pass (b := (Block.add (Block.part data18_2 1425 2487) (Block.part data18_3 0 2151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_2 1425 2487 (by decide +kernel)) (Block.ok.part holds18_3 0 2151 (by decide +kernel)))

theorem holds17_1 : Block.ok 16 data17_1 :=
  Block.pass (b := (Block.add (Block.part data18_1 738 3173) (Block.part data18_2 0 1425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds18_1 738 3173 (by decide +kernel)) (Block.ok.part holds18_2 0 1425 (by decide +kernel)))

theorem holds17_0 : Block.ok 16 data17_0 :=
  Block.pass (b := (Block.add data18_0 (Block.part data18_1 0 738))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds18_0 (Block.ok.part holds18_1 0 738 (by decide +kernel)))

theorem holds16_18 : Block.ok 16 data16_18 :=
  Block.pass (b := (Block.add (Block.part data17_21 3038 984) data17_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_21 3038 984 (by decide +kernel)) holds17_22)

theorem holds16_17 : Block.ok 16 data16_17 :=
  Block.pass (b := (Block.add (Block.part data17_20 2155 1868) (Block.part data17_21 0 3038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_20 2155 1868 (by decide +kernel)) (Block.ok.part holds17_21 0 3038 (by decide +kernel)))

theorem holds16_16 : Block.ok 16 data16_16 :=
  Block.pass (b := (Block.add (Block.part data17_19 1266 2756) (Block.part data17_20 0 2155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_19 1266 2756 (by decide +kernel)) (Block.ok.part holds17_20 0 2155 (by decide +kernel)))

theorem holds16_15 : Block.ok 16 data16_15 :=
  Block.pass (b := (Block.add (Block.part data17_18 453 3570) (Block.part data17_19 0 1266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_18 453 3570 (by decide +kernel)) (Block.ok.part holds17_19 0 1266 (by decide +kernel)))

theorem holds16_14 : Block.ok 16 data16_14 :=
  Block.pass (b := (Block.add (Block.part data17_16 3577 446) (Block.add data17_17 (Block.part data17_18 0 453)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_16 3577 446 (by decide +kernel)) (Block.ok.add holds17_17 (Block.ok.part holds17_18 0 453 (by decide +kernel))))

theorem holds16_13 : Block.ok 16 data16_13 :=
  Block.pass (b := (Block.add (Block.part data17_15 2854 1168) (Block.part data17_16 0 3577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_15 2854 1168 (by decide +kernel)) (Block.ok.part holds17_16 0 3577 (by decide +kernel)))

theorem holds16_12 : Block.ok 16 data16_12 :=
  Block.pass (b := (Block.add (Block.part data17_14 2035 1987) (Block.part data17_15 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_14 2035 1987 (by decide +kernel)) (Block.ok.part holds17_15 0 2854 (by decide +kernel)))

theorem holds16_11 : Block.ok 16 data16_11 :=
  Block.pass (b := (Block.add (Block.part data17_13 1309 2714) (Block.part data17_14 0 2035))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_13 1309 2714 (by decide +kernel)) (Block.ok.part holds17_14 0 2035 (by decide +kernel)))

theorem holds16_10 : Block.ok 16 data16_10 :=
  Block.pass (b := (Block.add (Block.part data17_12 609 3413) (Block.part data17_13 0 1309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_12 609 3413 (by decide +kernel)) (Block.ok.part holds17_13 0 1309 (by decide +kernel)))

theorem holds16_9 : Block.ok 16 data16_9 :=
  Block.pass (b := (Block.add (Block.part data17_10 3835 187) (Block.add data17_11 (Block.part data17_12 0 609)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_10 3835 187 (by decide +kernel)) (Block.ok.add holds17_11 (Block.ok.part holds17_12 0 609 (by decide +kernel))))

theorem holds16_8 : Block.ok 16 data16_8 :=
  Block.pass (b := (Block.add (Block.part data17_9 3060 963) (Block.part data17_10 0 3835))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_9 3060 963 (by decide +kernel)) (Block.ok.part holds17_10 0 3835 (by decide +kernel)))

theorem holds16_7 : Block.ok 16 data16_7 :=
  Block.pass (b := (Block.add (Block.part data17_8 2221 1801) (Block.part data17_9 0 3060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_8 2221 1801 (by decide +kernel)) (Block.ok.part holds17_9 0 3060 (by decide +kernel)))

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_7 1443 2579) (Block.part data17_8 0 2221))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_7 1443 2579 (by decide +kernel)) (Block.ok.part holds17_8 0 2221 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_6 767 3256) (Block.part data17_7 0 1443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_6 767 3256 (by decide +kernel)) (Block.ok.part holds17_7 0 1443 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_4 3919 104) (Block.add data17_5 (Block.part data17_6 0 767)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3919 104 (by decide +kernel)) (Block.ok.add holds17_5 (Block.ok.part holds17_6 0 767 (by decide +kernel))))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_3 2954 1068) (Block.part data17_4 0 3919))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 2954 1068 (by decide +kernel)) (Block.ok.part holds17_4 0 3919 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_2 1967 2056) (Block.part data17_3 0 2954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 1967 2056 (by decide +kernel)) (Block.ok.part holds17_3 0 2954 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_1 956 3066) (Block.part data17_2 0 1967))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 956 3066 (by decide +kernel)) (Block.ok.part holds17_2 0 1967 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.add data17_0 (Block.part data17_1 0 956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds17_0 (Block.ok.part holds17_1 0 956 (by decide +kernel)))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_17 2788 1190) data16_18)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 2788 1190 (by decide +kernel)) holds16_18)

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_16 1627 2351) (Block.part data16_17 0 2788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_16 1627 2351 (by decide +kernel)) (Block.ok.part holds16_17 0 2788 (by decide +kernel)))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_15 561 3417) (Block.part data16_16 0 1627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 561 3417 (by decide +kernel)) (Block.ok.part holds16_16 0 1627 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_13 3503 475) (Block.add data16_14 (Block.part data16_15 0 561)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_13 3503 475 (by decide +kernel)) (Block.ok.add holds16_14 (Block.ok.part holds16_15 0 561 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_12 2478 1501) (Block.part data16_13 0 3503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 2478 1501 (by decide +kernel)) (Block.ok.part holds16_13 0 3503 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_11 1352 2626) (Block.part data16_12 0 2478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1352 2626 (by decide +kernel)) (Block.ok.part holds16_12 0 2478 (by decide +kernel)))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_10 290 3688) (Block.part data16_11 0 1352))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 290 3688 (by decide +kernel)) (Block.ok.part holds16_11 0 1352 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_8 3314 664) (Block.add data16_9 (Block.part data16_10 0 290)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 3314 664 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 290 (by decide +kernel))))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_7 2337 1641) (Block.part data16_8 0 3314))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 2337 1641 (by decide +kernel)) (Block.ok.part holds16_8 0 3314 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_6 1283 2696) (Block.part data16_7 0 2337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 1283 2696 (by decide +kernel)) (Block.ok.part holds16_7 0 2337 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 325 3653) (Block.part data16_6 0 1283))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 325 3653 (by decide +kernel)) (Block.ok.part holds16_6 0 1283 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 3303 675) (Block.add data16_4 (Block.part data16_5 0 325)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 3303 675 (by decide +kernel)) (Block.ok.add holds16_4 (Block.ok.part holds16_5 0 325 (by decide +kernel))))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 2265 1713) (Block.part data16_3 0 3303))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 2265 1713 (by decide +kernel)) (Block.ok.part holds16_3 0 3303 (by decide +kernel)))
