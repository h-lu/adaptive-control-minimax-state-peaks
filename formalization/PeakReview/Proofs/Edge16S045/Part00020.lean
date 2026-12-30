module

public import PeakReview.Proofs.Edge16S045.Part00013

/-! Terminal root 16. The kernel checks every transition on 167,031 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S045
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_17 : Block.ok 16 data21_17 :=
  Block.pass (b := (Block.add (Block.part data22_11 3753 181) (Block.part data22_12 0 3530))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_11 3753 181 (by decide +kernel)) (Block.ok.part holds22_12 0 3530 (by decide +kernel)))

theorem holds21_16 : Block.ok 16 data21_16 :=
  Block.pass (b := (Block.part data22_11 150 3603)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_11 150 3603 (by decide +kernel))

theorem holds21_15 : Block.ok 16 data21_15 :=
  Block.pass (b := (Block.add (Block.part data22_10 561 3374) (Block.part data22_11 0 150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_10 561 3374 (by decide +kernel)) (Block.ok.part holds22_11 0 150 (by decide +kernel)))

theorem holds21_14 : Block.ok 16 data21_14 :=
  Block.pass (b := (Block.add (Block.part data22_9 1192 2742) (Block.part data22_10 0 561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_9 1192 2742 (by decide +kernel)) (Block.ok.part holds22_10 0 561 (by decide +kernel)))

theorem holds21_13 : Block.ok 16 data21_13 :=
  Block.pass (b := (Block.add (Block.part data22_8 1983 1952) (Block.part data22_9 0 1192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_8 1983 1952 (by decide +kernel)) (Block.ok.part holds22_9 0 1192 (by decide +kernel)))

theorem holds21_12 : Block.ok 16 data21_12 :=
  Block.pass (b := (Block.add (Block.part data22_7 2985 949) (Block.part data22_8 0 1983))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_7 2985 949 (by decide +kernel)) (Block.ok.part holds22_8 0 1983 (by decide +kernel)))

theorem holds21_11 : Block.ok 16 data21_11 :=
  Block.pass (b := (Block.part data22_7 145 2840)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_7 145 2840 (by decide +kernel))

theorem holds21_10 : Block.ok 16 data21_10 :=
  Block.pass (b := (Block.add (Block.part data22_6 1310 2624) (Block.part data22_7 0 145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_6 1310 2624 (by decide +kernel)) (Block.ok.part holds22_7 0 145 (by decide +kernel)))

theorem holds21_9 : Block.ok 16 data21_9 :=
  Block.pass (b := (Block.add (Block.part data22_5 2517 1418) (Block.part data22_6 0 1310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_5 2517 1418 (by decide +kernel)) (Block.ok.part holds22_6 0 1310 (by decide +kernel)))

theorem holds21_8 : Block.ok 16 data21_8 :=
  Block.pass (b := (Block.add (Block.part data22_4 3773 161) (Block.part data22_5 0 2517))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 3773 161 (by decide +kernel)) (Block.ok.part holds22_5 0 2517 (by decide +kernel)))

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.part data22_4 1223 2550)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_4 1223 2550 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_3 2630 1304) (Block.part data22_4 0 1223))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2630 1304 (by decide +kernel)) (Block.ok.part holds22_4 0 1223 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.part data22_3 64 2566)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_3 64 2566 (by decide +kernel))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 1641 2294) (Block.part data22_3 0 64))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 1641 2294 (by decide +kernel)) (Block.ok.part holds22_3 0 64 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3209 725) (Block.part data22_2 0 1641))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3209 725 (by decide +kernel)) (Block.ok.part holds22_2 0 1641 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 813 2396)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 813 2396 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2277 1657) (Block.part data22_1 0 813))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2277 1657 (by decide +kernel)) (Block.ok.part holds22_1 0 813 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2277)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2277 (by decide +kernel))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.part data21_23 722 3295)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_23 722 3295 (by decide +kernel))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_22 1317 2700) (Block.part data21_23 0 722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 1317 2700 (by decide +kernel)) (Block.ok.part holds21_23 0 722 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_21 1778 2238) (Block.part data21_22 0 1317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 1778 2238 (by decide +kernel)) (Block.ok.part holds21_22 0 1317 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_20 2045 1972) (Block.part data21_21 0 1778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 2045 1972 (by decide +kernel)) (Block.ok.part holds21_21 0 1778 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_19 2437 1579) (Block.part data21_20 0 2045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 2437 1579 (by decide +kernel)) (Block.ok.part holds21_20 0 2045 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_18 2907 1110) (Block.part data21_19 0 2437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 2907 1110 (by decide +kernel)) (Block.ok.part holds21_19 0 2437 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_17 3487 530) (Block.part data21_18 0 2907))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 3487 530 (by decide +kernel)) (Block.ok.part holds21_18 0 2907 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.add (Block.part data21_16 4005 11) (Block.part data21_17 0 3487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 4005 11 (by decide +kernel)) (Block.ok.part holds21_17 0 3487 (by decide +kernel)))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.part data21_16 711 3294)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_16 711 3294 (by decide +kernel))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_15 1427 2590) (Block.part data21_16 0 711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 1427 2590 (by decide +kernel)) (Block.ok.part holds21_16 0 711 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_14 2195 1821) (Block.part data21_15 0 1427))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2195 1821 (by decide +kernel)) (Block.ok.part holds21_15 0 1427 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_13 2872 1145) (Block.part data21_14 0 2195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2872 1145 (by decide +kernel)) (Block.ok.part holds21_14 0 2195 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_12 3796 220) (Block.part data21_13 0 2872))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 3796 220 (by decide +kernel)) (Block.ok.part holds21_13 0 2872 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.part data21_12 702 3094)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 702 3094 (by decide +kernel))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_11 1731 2286) (Block.part data21_12 0 702))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 1731 2286 (by decide +kernel)) (Block.ok.part holds21_12 0 702 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_10 2825 1192) (Block.part data21_11 0 1731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2825 1192 (by decide +kernel)) (Block.ok.part holds21_11 0 1731 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_9 3884 132) (Block.part data21_10 0 2825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3884 132 (by decide +kernel)) (Block.ok.part holds21_10 0 2825 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.part data21_9 897 2987)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 897 2987 (by decide +kernel))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_8 2026 1991) (Block.part data21_9 0 897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2026 1991 (by decide +kernel)) (Block.ok.part holds21_9 0 897 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_7 3204 812) (Block.part data21_8 0 2026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3204 812 (by decide +kernel)) (Block.ok.part holds21_8 0 2026 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.part data21_7 450 2754)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_7 450 2754 (by decide +kernel))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_6 1645 2372) (Block.part data21_7 0 450))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1645 2372 (by decide +kernel)) (Block.ok.part holds21_7 0 450 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 2740 1277) (Block.part data21_6 0 1645))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2740 1277 (by decide +kernel)) (Block.ok.part holds21_6 0 1645 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_4 3863 153) (Block.part data21_5 0 2740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3863 153 (by decide +kernel)) (Block.ok.part holds21_5 0 2740 (by decide +kernel)))
