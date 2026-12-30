module

public import PeakReview.Proofs.Edge16S101S011.Part00020

/-! Terminal root 16. The kernel checks every transition on 163,332 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 1089 2891) (Block.part data7_3 0 1869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1089 2891 (by decide +kernel)) (Block.ok.part holds7_3 0 1869 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 512 3467) (Block.part data7_2 0 1089))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 512 3467 (by decide +kernel)) (Block.ok.part holds7_2 0 1089 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 512))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 512 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_24 3749 188) data6_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 3749 188 (by decide +kernel)) holds6_25)

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_23 3651 286) (Block.part data6_24 0 3749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 3651 286 (by decide +kernel)) (Block.ok.part holds6_24 0 3749 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_22 3603 335) (Block.part data6_23 0 3651))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3603 335 (by decide +kernel)) (Block.ok.part holds6_23 0 3651 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_21 3474 463) (Block.part data6_22 0 3603))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 3474 463 (by decide +kernel)) (Block.ok.part holds6_22 0 3603 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_20 3217 720) (Block.part data6_21 0 3474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 3217 720 (by decide +kernel)) (Block.ok.part holds6_21 0 3474 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_19 3026 912) (Block.part data6_20 0 3217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 3026 912 (by decide +kernel)) (Block.ok.part holds6_20 0 3217 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_18 2659 1278) (Block.part data6_19 0 3026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2659 1278 (by decide +kernel)) (Block.ok.part holds6_19 0 3026 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_17 2063 1874) (Block.part data6_18 0 2659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 2063 1874 (by decide +kernel)) (Block.ok.part holds6_18 0 2659 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 1442 2496) (Block.part data6_17 0 2063))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 1442 2496 (by decide +kernel)) (Block.ok.part holds6_17 0 2063 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_15 848 3089) (Block.part data6_16 0 1442))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 848 3089 (by decide +kernel)) (Block.ok.part holds6_16 0 1442 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_14 286 3651) (Block.part data6_15 0 848))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 286 3651 (by decide +kernel)) (Block.ok.part holds6_15 0 848 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 3679 259) (Block.add data6_13 (Block.part data6_14 0 286)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 3679 259 (by decide +kernel)) (Block.ok.add holds6_13 (Block.ok.part holds6_14 0 286 (by decide +kernel))))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 3136 801) (Block.part data6_12 0 3679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 3136 801 (by decide +kernel)) (Block.ok.part holds6_12 0 3679 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 2636 1301) (Block.part data6_11 0 3136))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 2636 1301 (by decide +kernel)) (Block.ok.part holds6_11 0 3136 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 2112 1826) (Block.part data6_10 0 2636))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 2112 1826 (by decide +kernel)) (Block.ok.part holds6_10 0 2636 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 1561 2376) (Block.part data6_9 0 2112))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 1561 2376 (by decide +kernel)) (Block.ok.part holds6_9 0 2112 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 1011 2926) (Block.part data6_8 0 1561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1011 2926 (by decide +kernel)) (Block.ok.part holds6_8 0 1561 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_6 427 3511) (Block.part data6_7 0 1011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 427 3511 (by decide +kernel)) (Block.ok.part holds6_7 0 1011 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 3575 362) (Block.add data6_5 (Block.part data6_6 0 427)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3575 362 (by decide +kernel)) (Block.ok.add holds6_5 (Block.ok.part holds6_6 0 427 (by decide +kernel))))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 2643 1295) (Block.part data6_4 0 3575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2643 1295 (by decide +kernel)) (Block.ok.part holds6_4 0 3575 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1669 2268) (Block.part data6_3 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1669 2268 (by decide +kernel)) (Block.ok.part holds6_3 0 2643 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 821 3116) (Block.part data6_2 0 1669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 821 3116 (by decide +kernel)) (Block.ok.part holds6_2 0 1669 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 821))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 821 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_21 3437 468) data5_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 3437 468 (by decide +kernel)) holds5_22)

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_20 2966 939) (Block.part data5_21 0 3437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 2966 939 (by decide +kernel)) (Block.ok.part holds5_21 0 3437 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_19 2647 1258) (Block.part data5_20 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 2647 1258 (by decide +kernel)) (Block.ok.part holds5_20 0 2966 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_18 2202 1704) (Block.part data5_19 0 2647))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 2202 1704 (by decide +kernel)) (Block.ok.part holds5_19 0 2647 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_17 1535 2370) (Block.part data5_18 0 2202))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 1535 2370 (by decide +kernel)) (Block.ok.part holds5_18 0 2202 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_16 994 2911) (Block.part data5_17 0 1535))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 994 2911 (by decide +kernel)) (Block.ok.part holds5_17 0 1535 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_15 301 3604) (Block.part data5_16 0 994))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 301 3604 (by decide +kernel)) (Block.ok.part holds5_16 0 994 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_13 3537 369) (Block.add data5_14 (Block.part data5_15 0 301)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 3537 369 (by decide +kernel)) (Block.ok.add holds5_14 (Block.ok.part holds5_15 0 301 (by decide +kernel))))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_12 2914 991) (Block.part data5_13 0 3537))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 2914 991 (by decide +kernel)) (Block.ok.part holds5_13 0 3537 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_11 2264 1641) (Block.part data5_12 0 2914))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 2264 1641 (by decide +kernel)) (Block.ok.part holds5_12 0 2914 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_10 1627 2278) (Block.part data5_11 0 2264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1627 2278 (by decide +kernel)) (Block.ok.part holds5_11 0 2264 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 943 2963) (Block.part data5_10 0 1627))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 943 2963 (by decide +kernel)) (Block.ok.part holds5_10 0 1627 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 384 3521) (Block.part data5_9 0 943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 384 3521 (by decide +kernel)) (Block.ok.part holds5_9 0 943 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 3756 149) (Block.add data5_7 (Block.part data5_8 0 384)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 3756 149 (by decide +kernel)) (Block.ok.add holds5_7 (Block.ok.part holds5_8 0 384 (by decide +kernel))))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 3218 687) (Block.part data5_6 0 3756))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 3218 687 (by decide +kernel)) (Block.ok.part holds5_6 0 3756 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 2768 1138) (Block.part data5_5 0 3218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 2768 1138 (by decide +kernel)) (Block.ok.part holds5_5 0 3218 (by decide +kernel)))
