module

public import PeakReview.Proofs.Press8.Part00049

/-! Terminal root 8. The kernel checks every transition on 146,746 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds41_25 : Block.ok 8 data41_25 :=
  Block.pass (b := (Block.add (Block.part data42_15 3793 300) (Block.part data42_16 0 2552))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_15 3793 300 (by decide +kernel)) (Block.ok.part holds42_16 0 2552 (by decide +kernel)))

theorem holds41_24 : Block.ok 8 data41_24 :=
  Block.pass (b := (Block.part data42_15 893 2900)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_15 893 2900 (by decide +kernel))

theorem holds41_23 : Block.ok 8 data41_23 :=
  Block.pass (b := (Block.add (Block.part data42_14 1939 2154) (Block.part data42_15 0 893))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_14 1939 2154 (by decide +kernel)) (Block.ok.part holds42_15 0 893 (by decide +kernel)))

theorem holds41_22 : Block.ok 8 data41_22 :=
  Block.pass (b := (Block.add (Block.part data42_13 3245 848) (Block.part data42_14 0 1939))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_13 3245 848 (by decide +kernel)) (Block.ok.part holds42_14 0 1939 (by decide +kernel)))

theorem holds41_21 : Block.ok 8 data41_21 :=
  Block.pass (b := (Block.part data42_13 454 2791)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_13 454 2791 (by decide +kernel))

theorem holds41_20 : Block.ok 8 data41_20 :=
  Block.pass (b := (Block.add (Block.part data42_12 1827 2266) (Block.part data42_13 0 454))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_12 1827 2266 (by decide +kernel)) (Block.ok.part holds42_13 0 454 (by decide +kernel)))

theorem holds41_19 : Block.ok 8 data41_19 :=
  Block.pass (b := (Block.add (Block.part data42_11 3185 908) (Block.part data42_12 0 1827))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_11 3185 908 (by decide +kernel)) (Block.ok.part holds42_12 0 1827 (by decide +kernel)))

theorem holds41_18 : Block.ok 8 data41_18 :=
  Block.pass (b := (Block.part data42_11 551 2634)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_11 551 2634 (by decide +kernel))

theorem holds41_17 : Block.ok 8 data41_17 :=
  Block.pass (b := (Block.add (Block.part data42_10 2087 2007) (Block.part data42_11 0 551))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_10 2087 2007 (by decide +kernel)) (Block.ok.part holds42_11 0 551 (by decide +kernel)))

theorem holds41_16 : Block.ok 8 data41_16 :=
  Block.pass (b := (Block.add (Block.part data42_9 3607 486) (Block.part data42_10 0 2087))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_9 3607 486 (by decide +kernel)) (Block.ok.part holds42_10 0 2087 (by decide +kernel)))

theorem holds41_15 : Block.ok 8 data41_15 :=
  Block.pass (b := (Block.part data42_9 1044 2563)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_9 1044 2563 (by decide +kernel))

theorem holds41_14 : Block.ok 8 data41_14 :=
  Block.pass (b := (Block.add (Block.part data42_8 2511 1582) (Block.part data42_9 0 1044))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_8 2511 1582 (by decide +kernel)) (Block.ok.part holds42_9 0 1044 (by decide +kernel)))

theorem holds41_13 : Block.ok 8 data41_13 :=
  Block.pass (b := (Block.add (Block.part data42_7 3997 96) (Block.part data42_8 0 2511))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_7 3997 96 (by decide +kernel)) (Block.ok.part holds42_8 0 2511 (by decide +kernel)))

theorem holds41_12 : Block.ok 8 data41_12 :=
  Block.pass (b := (Block.part data42_7 1162 2835)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_7 1162 2835 (by decide +kernel))

theorem holds41_11 : Block.ok 8 data41_11 :=
  Block.pass (b := (Block.add (Block.part data42_6 2459 1634) (Block.part data42_7 0 1162))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_6 2459 1634 (by decide +kernel)) (Block.ok.part holds42_7 0 1162 (by decide +kernel)))

theorem holds41_10 : Block.ok 8 data41_10 :=
  Block.pass (b := (Block.add (Block.part data42_5 3925 169) (Block.part data42_6 0 2459))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_5 3925 169 (by decide +kernel)) (Block.ok.part holds42_6 0 2459 (by decide +kernel)))

theorem holds41_9 : Block.ok 8 data41_9 :=
  Block.pass (b := (Block.part data42_5 1371 2554)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_5 1371 2554 (by decide +kernel))

theorem holds41_8 : Block.ok 8 data41_8 :=
  Block.pass (b := (Block.add (Block.part data42_4 2809 1284) (Block.part data42_5 0 1371))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_4 2809 1284 (by decide +kernel)) (Block.ok.part holds42_5 0 1371 (by decide +kernel)))

theorem holds41_7 : Block.ok 8 data41_7 :=
  Block.pass (b := (Block.part data42_4 357 2452)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_4 357 2452 (by decide +kernel))

theorem holds41_6 : Block.ok 8 data41_6 :=
  Block.pass (b := (Block.add (Block.part data42_3 2157 1936) (Block.part data42_4 0 357))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_3 2157 1936 (by decide +kernel)) (Block.ok.part holds42_4 0 357 (by decide +kernel)))

theorem holds41_5 : Block.ok 8 data41_5 :=
  Block.pass (b := (Block.add (Block.part data42_2 4011 82) (Block.part data42_3 0 2157))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_2 4011 82 (by decide +kernel)) (Block.ok.part holds42_3 0 2157 (by decide +kernel)))

theorem holds41_4 : Block.ok 8 data41_4 :=
  Block.pass (b := (Block.part data42_2 1592 2419)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_2 1592 2419 (by decide +kernel))

theorem holds41_3 : Block.ok 8 data41_3 :=
  Block.pass (b := (Block.add (Block.part data42_1 3342 751) (Block.part data42_2 0 1592))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_1 3342 751 (by decide +kernel)) (Block.ok.part holds42_2 0 1592 (by decide +kernel)))

theorem holds41_2 : Block.ok 8 data41_2 :=
  Block.pass (b := (Block.part data42_1 1012 2330)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_1 1012 2330 (by decide +kernel))

theorem holds41_1 : Block.ok 8 data41_1 :=
  Block.pass (b := (Block.add (Block.part data42_0 2564 1529) (Block.part data42_1 0 1012))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds42_0 2564 1529 (by decide +kernel)) (Block.ok.part holds42_1 0 1012 (by decide +kernel)))

theorem holds41_0 : Block.ok 8 data41_0 :=
  Block.pass (b := (Block.part data42_0 0 2564)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds42_0 0 2564 (by decide +kernel))

theorem holds40_121 : Block.ok 8 data40_121 :=
  Block.pass (b := (Block.part data41_95 1199 2881)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_95 1199 2881 (by decide +kernel))

theorem holds40_120 : Block.ok 8 data40_120 :=
  Block.pass (b := (Block.add (Block.part data41_94 2200 1879) (Block.part data41_95 0 1199))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_94 2200 1879 (by decide +kernel)) (Block.ok.part holds41_95 0 1199 (by decide +kernel)))

theorem holds40_119 : Block.ok 8 data40_119 :=
  Block.pass (b := (Block.add (Block.part data41_93 3140 939) (Block.part data41_94 0 2200))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_93 3140 939 (by decide +kernel)) (Block.ok.part holds41_94 0 2200 (by decide +kernel)))

theorem holds40_118 : Block.ok 8 data40_118 :=
  Block.pass (b := (Block.add (Block.part data41_92 3948 131) (Block.part data41_93 0 3140))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_92 3948 131 (by decide +kernel)) (Block.ok.part holds41_93 0 3140 (by decide +kernel)))

theorem holds40_117 : Block.ok 8 data40_117 :=
  Block.pass (b := (Block.part data41_92 652 3296)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_92 652 3296 (by decide +kernel))

theorem holds40_116 : Block.ok 8 data40_116 :=
  Block.pass (b := (Block.add (Block.part data41_91 1417 2662) (Block.part data41_92 0 652))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_91 1417 2662 (by decide +kernel)) (Block.ok.part holds41_92 0 652 (by decide +kernel)))

theorem holds40_115 : Block.ok 8 data40_115 :=
  Block.pass (b := (Block.add (Block.part data41_90 2116 1963) (Block.part data41_91 0 1417))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_90 2116 1963 (by decide +kernel)) (Block.ok.part holds41_91 0 1417 (by decide +kernel)))

theorem holds40_114 : Block.ok 8 data40_114 :=
  Block.pass (b := (Block.add (Block.part data41_89 2861 1218) (Block.part data41_90 0 2116))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_89 2861 1218 (by decide +kernel)) (Block.ok.part holds41_90 0 2116 (by decide +kernel)))

theorem holds40_113 : Block.ok 8 data40_113 :=
  Block.pass (b := (Block.add (Block.part data41_88 3661 418) (Block.part data41_89 0 2861))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds41_88 3661 418 (by decide +kernel)) (Block.ok.part holds41_89 0 2861 (by decide +kernel)))

theorem holds40_112 : Block.ok 8 data40_112 :=
  Block.pass (b := (Block.part data41_88 347 3314)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds41_88 347 3314 (by decide +kernel))
