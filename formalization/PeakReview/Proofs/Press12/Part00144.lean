module

public import PeakReview.Proofs.Press12.Part00138

/-! Terminal root 12. The kernel checks every transition on 146,813 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds35_22 : Block.ok 12 data35_22 :=
  Block.pass (b := (Block.add (Block.part data36_25 400 3673) (Block.part data36_26 0 888))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_25 400 3673 (by decide +kernel)) (Block.ok.part holds36_26 0 888 (by decide +kernel)))

theorem holds35_21 : Block.ok 12 data35_21 :=
  Block.pass (b := (Block.add (Block.part data36_24 16 4057) (Block.part data36_25 0 400))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_24 16 4057 (by decide +kernel)) (Block.ok.part holds36_25 0 400 (by decide +kernel)))

theorem holds35_20 : Block.ok 12 data35_20 :=
  Block.pass (b := (Block.add (Block.part data36_22 3725 348) (Block.add data36_23 (Block.part data36_24 0 16)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_22 3725 348 (by decide +kernel)) (Block.ok.add holds36_23 (Block.ok.part holds36_24 0 16 (by decide +kernel))))

theorem holds35_19 : Block.ok 12 data35_19 :=
  Block.pass (b := (Block.add (Block.part data36_21 3339 734) (Block.part data36_22 0 3725))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_21 3339 734 (by decide +kernel)) (Block.ok.part holds36_22 0 3725 (by decide +kernel)))

theorem holds35_18 : Block.ok 12 data35_18 :=
  Block.pass (b := (Block.add (Block.part data36_20 2932 1141) (Block.part data36_21 0 3339))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_20 2932 1141 (by decide +kernel)) (Block.ok.part holds36_21 0 3339 (by decide +kernel)))

theorem holds35_17 : Block.ok 12 data35_17 :=
  Block.pass (b := (Block.add (Block.part data36_19 2467 1606) (Block.part data36_20 0 2932))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_19 2467 1606 (by decide +kernel)) (Block.ok.part holds36_20 0 2932 (by decide +kernel)))

theorem holds35_16 : Block.ok 12 data35_16 :=
  Block.pass (b := (Block.add (Block.part data36_18 2001 2072) (Block.part data36_19 0 2467))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_18 2001 2072 (by decide +kernel)) (Block.ok.part holds36_19 0 2467 (by decide +kernel)))

theorem holds35_15 : Block.ok 12 data35_15 :=
  Block.pass (b := (Block.add (Block.part data36_17 1532 2541) (Block.part data36_18 0 2001))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_17 1532 2541 (by decide +kernel)) (Block.ok.part holds36_18 0 2001 (by decide +kernel)))

theorem holds35_14 : Block.ok 12 data35_14 :=
  Block.pass (b := (Block.add (Block.part data36_16 1113 2960) (Block.part data36_17 0 1532))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_16 1113 2960 (by decide +kernel)) (Block.ok.part holds36_17 0 1532 (by decide +kernel)))

theorem holds35_13 : Block.ok 12 data35_13 :=
  Block.pass (b := (Block.add (Block.part data36_15 724 3349) (Block.part data36_16 0 1113))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_15 724 3349 (by decide +kernel)) (Block.ok.part holds36_16 0 1113 (by decide +kernel)))

theorem holds35_12 : Block.ok 12 data35_12 :=
  Block.pass (b := (Block.add (Block.part data36_14 225 3848) (Block.part data36_15 0 724))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_14 225 3848 (by decide +kernel)) (Block.ok.part holds36_15 0 724 (by decide +kernel)))

theorem holds35_11 : Block.ok 12 data35_11 :=
  Block.pass (b := (Block.add (Block.part data36_12 3678 395) (Block.add data36_13 (Block.part data36_14 0 225)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_12 3678 395 (by decide +kernel)) (Block.ok.add holds36_13 (Block.ok.part holds36_14 0 225 (by decide +kernel))))

theorem holds35_10 : Block.ok 12 data35_10 :=
  Block.pass (b := (Block.add (Block.part data36_11 2884 1189) (Block.part data36_12 0 3678))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_11 2884 1189 (by decide +kernel)) (Block.ok.part holds36_12 0 3678 (by decide +kernel)))

theorem holds35_9 : Block.ok 12 data35_9 :=
  Block.pass (b := (Block.add (Block.part data36_10 2135 1938) (Block.part data36_11 0 2884))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_10 2135 1938 (by decide +kernel)) (Block.ok.part holds36_11 0 2884 (by decide +kernel)))

theorem holds35_8 : Block.ok 12 data35_8 :=
  Block.pass (b := (Block.add (Block.part data36_9 1429 2644) (Block.part data36_10 0 2135))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_9 1429 2644 (by decide +kernel)) (Block.ok.part holds36_10 0 2135 (by decide +kernel)))

theorem holds35_7 : Block.ok 12 data35_7 :=
  Block.pass (b := (Block.add (Block.part data36_8 691 3382) (Block.part data36_9 0 1429))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_8 691 3382 (by decide +kernel)) (Block.ok.part holds36_9 0 1429 (by decide +kernel)))

theorem holds35_6 : Block.ok 12 data35_6 :=
  Block.pass (b := (Block.add (Block.part data36_6 4013 60) (Block.add data36_7 (Block.part data36_8 0 691)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_6 4013 60 (by decide +kernel)) (Block.ok.add holds36_7 (Block.ok.part holds36_8 0 691 (by decide +kernel))))

theorem holds35_5 : Block.ok 12 data35_5 :=
  Block.pass (b := (Block.add (Block.part data36_5 3212 861) (Block.part data36_6 0 4013))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_5 3212 861 (by decide +kernel)) (Block.ok.part holds36_6 0 4013 (by decide +kernel)))

theorem holds35_4 : Block.ok 12 data35_4 :=
  Block.pass (b := (Block.add (Block.part data36_4 2465 1608) (Block.part data36_5 0 3212))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_4 2465 1608 (by decide +kernel)) (Block.ok.part holds36_5 0 3212 (by decide +kernel)))

theorem holds35_3 : Block.ok 12 data35_3 :=
  Block.pass (b := (Block.add (Block.part data36_3 1704 2369) (Block.part data36_4 0 2465))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_3 1704 2369 (by decide +kernel)) (Block.ok.part holds36_4 0 2465 (by decide +kernel)))

theorem holds35_2 : Block.ok 12 data35_2 :=
  Block.pass (b := (Block.add (Block.part data36_2 1012 3061) (Block.part data36_3 0 1704))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_2 1012 3061 (by decide +kernel)) (Block.ok.part holds36_3 0 1704 (by decide +kernel)))

theorem holds35_1 : Block.ok 12 data35_1 :=
  Block.pass (b := (Block.add (Block.part data36_1 500 3573) (Block.part data36_2 0 1012))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds36_1 500 3573 (by decide +kernel)) (Block.ok.part holds36_2 0 1012 (by decide +kernel)))

theorem holds35_0 : Block.ok 12 data35_0 :=
  Block.pass (b := (Block.add data36_0 (Block.part data36_1 0 500))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds36_0 (Block.ok.part holds36_1 0 500 (by decide +kernel)))

theorem holds34_109 : Block.ok 12 data34_109 :=
  Block.pass (b := (Block.add (Block.part data35_122 3835 241) data35_123)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_122 3835 241 (by decide +kernel)) holds35_123)

theorem holds34_108 : Block.ok 12 data34_108 :=
  Block.pass (b := (Block.add (Block.part data35_121 3493 583) (Block.part data35_122 0 3835))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_121 3493 583 (by decide +kernel)) (Block.ok.part holds35_122 0 3835 (by decide +kernel)))

theorem holds34_107 : Block.ok 12 data34_107 :=
  Block.pass (b := (Block.add (Block.part data35_120 3156 919) (Block.part data35_121 0 3493))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_120 3156 919 (by decide +kernel)) (Block.ok.part holds35_121 0 3493 (by decide +kernel)))

theorem holds34_106 : Block.ok 12 data34_106 :=
  Block.pass (b := (Block.add (Block.part data35_119 2878 1198) (Block.part data35_120 0 3156))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_119 2878 1198 (by decide +kernel)) (Block.ok.part holds35_120 0 3156 (by decide +kernel)))

theorem holds34_105 : Block.ok 12 data34_105 :=
  Block.pass (b := (Block.add (Block.part data35_118 2588 1488) (Block.part data35_119 0 2878))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_118 2588 1488 (by decide +kernel)) (Block.ok.part holds35_119 0 2878 (by decide +kernel)))

theorem holds34_104 : Block.ok 12 data34_104 :=
  Block.pass (b := (Block.add (Block.part data35_117 2231 1844) (Block.part data35_118 0 2588))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_117 2231 1844 (by decide +kernel)) (Block.ok.part holds35_118 0 2588 (by decide +kernel)))

theorem holds34_103 : Block.ok 12 data34_103 :=
  Block.pass (b := (Block.add (Block.part data35_116 1935 2141) (Block.part data35_117 0 2231))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_116 1935 2141 (by decide +kernel)) (Block.ok.part holds35_117 0 2231 (by decide +kernel)))

theorem holds34_102 : Block.ok 12 data34_102 :=
  Block.pass (b := (Block.add (Block.part data35_115 1584 2492) (Block.part data35_116 0 1935))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_115 1584 2492 (by decide +kernel)) (Block.ok.part holds35_116 0 1935 (by decide +kernel)))

theorem holds34_101 : Block.ok 12 data34_101 :=
  Block.pass (b := (Block.add (Block.part data35_114 1273 2802) (Block.part data35_115 0 1584))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_114 1273 2802 (by decide +kernel)) (Block.ok.part holds35_115 0 1584 (by decide +kernel)))

theorem holds34_100 : Block.ok 12 data34_100 :=
  Block.pass (b := (Block.add (Block.part data35_113 897 3179) (Block.part data35_114 0 1273))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_113 897 3179 (by decide +kernel)) (Block.ok.part holds35_114 0 1273 (by decide +kernel)))

theorem holds34_99 : Block.ok 12 data34_99 :=
  Block.pass (b := (Block.add (Block.part data35_112 707 3369) (Block.part data35_113 0 897))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_112 707 3369 (by decide +kernel)) (Block.ok.part holds35_113 0 897 (by decide +kernel)))

theorem holds34_98 : Block.ok 12 data34_98 :=
  Block.pass (b := (Block.add (Block.part data35_111 397 3678) (Block.part data35_112 0 707))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_111 397 3678 (by decide +kernel)) (Block.ok.part holds35_112 0 707 (by decide +kernel)))

theorem holds34_97 : Block.ok 12 data34_97 :=
  Block.pass (b := (Block.add (Block.part data35_110 51 4025) (Block.part data35_111 0 397))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds35_110 51 4025 (by decide +kernel)) (Block.ok.part holds35_111 0 397 (by decide +kernel)))
