module

public import PeakReview.Proofs.Press8.Part00091

/-! Terminal root 8. The kernel checks every transition on 147,411 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press8
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds39_36 : Block.ok 8 data39_36 :=
  Block.pass (b := (Block.add (Block.part data40_28 2762 1308) (Block.part data40_29 0 2204))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_28 2762 1308 (by decide +kernel)) (Block.ok.part holds40_29 0 2204 (by decide +kernel)))

theorem holds39_35 : Block.ok 8 data39_35 :=
  Block.pass (b := (Block.add (Block.part data40_27 3299 770) (Block.part data40_28 0 2762))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_27 3299 770 (by decide +kernel)) (Block.ok.part holds40_28 0 2762 (by decide +kernel)))

theorem holds39_34 : Block.ok 8 data39_34 :=
  Block.pass (b := (Block.add (Block.part data40_26 3935 134) (Block.part data40_27 0 3299))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_26 3935 134 (by decide +kernel)) (Block.ok.part holds40_27 0 3299 (by decide +kernel)))

theorem holds39_33 : Block.ok 8 data39_33 :=
  Block.pass (b := (Block.part data40_26 640 3295)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_26 640 3295 (by decide +kernel))

theorem holds39_32 : Block.ok 8 data39_32 :=
  Block.pass (b := (Block.add (Block.part data40_25 1360 2709) (Block.part data40_26 0 640))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_25 1360 2709 (by decide +kernel)) (Block.ok.part holds40_26 0 640 (by decide +kernel)))

theorem holds39_31 : Block.ok 8 data39_31 :=
  Block.pass (b := (Block.add (Block.part data40_24 2172 1897) (Block.part data40_25 0 1360))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_24 2172 1897 (by decide +kernel)) (Block.ok.part holds40_25 0 1360 (by decide +kernel)))

theorem holds39_30 : Block.ok 8 data39_30 :=
  Block.pass (b := (Block.add (Block.part data40_23 3009 1060) (Block.part data40_24 0 2172))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_23 3009 1060 (by decide +kernel)) (Block.ok.part holds40_24 0 2172 (by decide +kernel)))

theorem holds39_29 : Block.ok 8 data39_29 :=
  Block.pass (b := (Block.add (Block.part data40_22 3876 193) (Block.part data40_23 0 3009))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_22 3876 193 (by decide +kernel)) (Block.ok.part holds40_23 0 3009 (by decide +kernel)))

theorem holds39_28 : Block.ok 8 data39_28 :=
  Block.pass (b := (Block.part data40_22 632 3244)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_22 632 3244 (by decide +kernel))

theorem holds39_27 : Block.ok 8 data39_27 :=
  Block.pass (b := (Block.add (Block.part data40_21 1396 2674) (Block.part data40_22 0 632))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_21 1396 2674 (by decide +kernel)) (Block.ok.part holds40_22 0 632 (by decide +kernel)))

theorem holds39_26 : Block.ok 8 data39_26 :=
  Block.pass (b := (Block.add (Block.part data40_20 2090 1979) (Block.part data40_21 0 1396))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_20 2090 1979 (by decide +kernel)) (Block.ok.part holds40_21 0 1396 (by decide +kernel)))

theorem holds39_25 : Block.ok 8 data39_25 :=
  Block.pass (b := (Block.add (Block.part data40_19 2718 1351) (Block.part data40_20 0 2090))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_19 2718 1351 (by decide +kernel)) (Block.ok.part holds40_20 0 2090 (by decide +kernel)))

theorem holds39_24 : Block.ok 8 data39_24 :=
  Block.pass (b := (Block.add (Block.part data40_18 3536 533) (Block.part data40_19 0 2718))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_18 3536 533 (by decide +kernel)) (Block.ok.part holds40_19 0 2718 (by decide +kernel)))

theorem holds39_23 : Block.ok 8 data39_23 :=
  Block.pass (b := (Block.part data40_18 284 3252)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_18 284 3252 (by decide +kernel))

theorem holds39_22 : Block.ok 8 data39_22 :=
  Block.pass (b := (Block.add (Block.part data40_17 985 3084) (Block.part data40_18 0 284))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_17 985 3084 (by decide +kernel)) (Block.ok.part holds40_18 0 284 (by decide +kernel)))

theorem holds39_21 : Block.ok 8 data39_21 :=
  Block.pass (b := (Block.add (Block.part data40_16 1930 2139) (Block.part data40_17 0 985))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_16 1930 2139 (by decide +kernel)) (Block.ok.part holds40_17 0 985 (by decide +kernel)))

theorem holds39_20 : Block.ok 8 data39_20 :=
  Block.pass (b := (Block.add (Block.part data40_15 2937 1132) (Block.part data40_16 0 1930))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_15 2937 1132 (by decide +kernel)) (Block.ok.part holds40_16 0 1930 (by decide +kernel)))

theorem holds39_19 : Block.ok 8 data39_19 :=
  Block.pass (b := (Block.add (Block.part data40_14 3884 186) (Block.part data40_15 0 2937))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_14 3884 186 (by decide +kernel)) (Block.ok.part holds40_15 0 2937 (by decide +kernel)))

theorem holds39_18 : Block.ok 8 data39_18 :=
  Block.pass (b := (Block.part data40_14 820 3064)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_14 820 3064 (by decide +kernel))

theorem holds39_17 : Block.ok 8 data39_17 :=
  Block.pass (b := (Block.add (Block.part data40_13 1843 2226) (Block.part data40_14 0 820))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_13 1843 2226 (by decide +kernel)) (Block.ok.part holds40_14 0 820 (by decide +kernel)))

theorem holds39_16 : Block.ok 8 data39_16 :=
  Block.pass (b := (Block.add (Block.part data40_12 2842 1227) (Block.part data40_13 0 1843))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_12 2842 1227 (by decide +kernel)) (Block.ok.part holds40_13 0 1843 (by decide +kernel)))

theorem holds39_15 : Block.ok 8 data39_15 :=
  Block.pass (b := (Block.add (Block.part data40_11 3742 327) (Block.part data40_12 0 2842))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_11 3742 327 (by decide +kernel)) (Block.ok.part holds40_12 0 2842 (by decide +kernel)))

theorem holds39_14 : Block.ok 8 data39_14 :=
  Block.pass (b := (Block.part data40_11 492 3250)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_11 492 3250 (by decide +kernel))

theorem holds39_13 : Block.ok 8 data39_13 :=
  Block.pass (b := (Block.add (Block.part data40_10 1461 2608) (Block.part data40_11 0 492))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_10 1461 2608 (by decide +kernel)) (Block.ok.part holds40_11 0 492 (by decide +kernel)))

theorem holds39_12 : Block.ok 8 data39_12 :=
  Block.pass (b := (Block.add (Block.part data40_9 2183 1886) (Block.part data40_10 0 1461))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_9 2183 1886 (by decide +kernel)) (Block.ok.part holds40_10 0 1461 (by decide +kernel)))

theorem holds39_11 : Block.ok 8 data39_11 :=
  Block.pass (b := (Block.add (Block.part data40_8 2791 1278) (Block.part data40_9 0 2183))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_8 2791 1278 (by decide +kernel)) (Block.ok.part holds40_9 0 2183 (by decide +kernel)))

theorem holds39_10 : Block.ok 8 data39_10 :=
  Block.pass (b := (Block.add (Block.part data40_7 3495 575) (Block.part data40_8 0 2791))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_7 3495 575 (by decide +kernel)) (Block.ok.part holds40_8 0 2791 (by decide +kernel)))

theorem holds39_9 : Block.ok 8 data39_9 :=
  Block.pass (b := (Block.part data40_7 211 3284)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_7 211 3284 (by decide +kernel))

theorem holds39_8 : Block.ok 8 data39_8 :=
  Block.pass (b := (Block.add (Block.part data40_6 992 3077) (Block.part data40_7 0 211))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_6 992 3077 (by decide +kernel)) (Block.ok.part holds40_7 0 211 (by decide +kernel)))

theorem holds39_7 : Block.ok 8 data39_7 :=
  Block.pass (b := (Block.add (Block.part data40_5 1701 2368) (Block.part data40_6 0 992))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_5 1701 2368 (by decide +kernel)) (Block.ok.part holds40_6 0 992 (by decide +kernel)))

theorem holds39_6 : Block.ok 8 data39_6 :=
  Block.pass (b := (Block.add (Block.part data40_4 2520 1549) (Block.part data40_5 0 1701))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_4 2520 1549 (by decide +kernel)) (Block.ok.part holds40_5 0 1701 (by decide +kernel)))

theorem holds39_5 : Block.ok 8 data39_5 :=
  Block.pass (b := (Block.add (Block.part data40_3 3424 645) (Block.part data40_4 0 2520))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_3 3424 645 (by decide +kernel)) (Block.ok.part holds40_4 0 2520 (by decide +kernel)))

theorem holds39_4 : Block.ok 8 data39_4 :=
  Block.pass (b := (Block.part data40_3 282 3142)) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.part holds40_3 282 3142 (by decide +kernel))

theorem holds39_3 : Block.ok 8 data39_3 :=
  Block.pass (b := (Block.add (Block.part data40_2 1132 2937) (Block.part data40_3 0 282))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_2 1132 2937 (by decide +kernel)) (Block.ok.part holds40_3 0 282 (by decide +kernel)))

theorem holds39_2 : Block.ok 8 data39_2 :=
  Block.pass (b := (Block.add (Block.part data40_1 2000 2069) (Block.part data40_2 0 1132))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_1 2000 2069 (by decide +kernel)) (Block.ok.part holds40_2 0 1132 (by decide +kernel)))

theorem holds39_1 : Block.ok 8 data39_1 :=
  Block.pass (b := (Block.add (Block.part data40_0 3006 1063) (Block.part data40_1 0 2000))) (pressureRule 8 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds40_0 3006 1063 (by decide +kernel)) (Block.ok.part holds40_1 0 2000 (by decide +kernel)))
