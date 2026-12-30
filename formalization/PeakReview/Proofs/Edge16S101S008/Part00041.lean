module

public import PeakReview.Proofs.Edge16S101S008.Part00034

/-! Terminal root 16. The kernel checks every transition on 163,974 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_4 2206 1764) (Block.part data7_5 0 2668))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 2206 1764 (by decide +kernel)) (Block.ok.part holds7_5 0 2668 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_3 1680 2289) (Block.part data7_4 0 2206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1680 2289 (by decide +kernel)) (Block.ok.part holds7_4 0 2206 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 1090 2880) (Block.part data7_3 0 1680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 1090 2880 (by decide +kernel)) (Block.ok.part holds7_3 0 1680 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 622 3348) (Block.part data7_2 0 1090))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 622 3348 (by decide +kernel)) (Block.ok.part holds7_2 0 1090 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 622 (by decide +kernel)))

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_29 2670 1264) data6_30)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_29 2670 1264 (by decide +kernel)) holds6_30)

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_28 1469 2465) (Block.part data6_29 0 2670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_28 1469 2465 (by decide +kernel)) (Block.ok.part holds6_29 0 2670 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_27 309 3625) (Block.part data6_28 0 1469))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_27 309 3625 (by decide +kernel)) (Block.ok.part holds6_28 0 1469 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_25 2979 955) (Block.add data6_26 (Block.part data6_27 0 309)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 2979 955 (by decide +kernel)) (Block.ok.add holds6_26 (Block.ok.part holds6_27 0 309 (by decide +kernel))))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_24 1593 2341) (Block.part data6_25 0 2979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 1593 2341 (by decide +kernel)) (Block.ok.part holds6_25 0 2979 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_23 319 3615) (Block.part data6_24 0 1593))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 319 3615 (by decide +kernel)) (Block.ok.part holds6_24 0 1593 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_21 3039 895) (Block.add data6_22 (Block.part data6_23 0 319)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 3039 895 (by decide +kernel)) (Block.ok.add holds6_22 (Block.ok.part holds6_23 0 319 (by decide +kernel))))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_20 1731 2203) (Block.part data6_21 0 3039))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 1731 2203 (by decide +kernel)) (Block.ok.part holds6_21 0 3039 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_19 486 3448) (Block.part data6_20 0 1731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 486 3448 (by decide +kernel)) (Block.ok.part holds6_20 0 1731 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_17 3181 753) (Block.add data6_18 (Block.part data6_19 0 486)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 3181 753 (by decide +kernel)) (Block.ok.add holds6_18 (Block.ok.part holds6_19 0 486 (by decide +kernel))))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_16 2071 1863) (Block.part data6_17 0 3181))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 2071 1863 (by decide +kernel)) (Block.ok.part holds6_17 0 3181 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_15 925 3009) (Block.part data6_16 0 2071))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 925 3009 (by decide +kernel)) (Block.ok.part holds6_16 0 2071 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_13 3689 245) (Block.add data6_14 (Block.part data6_15 0 925)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3689 245 (by decide +kernel)) (Block.ok.add holds6_14 (Block.ok.part holds6_15 0 925 (by decide +kernel))))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_12 2600 1334) (Block.part data6_13 0 3689))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2600 1334 (by decide +kernel)) (Block.ok.part holds6_13 0 3689 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_11 1584 2350) (Block.part data6_12 0 2600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1584 2350 (by decide +kernel)) (Block.ok.part holds6_12 0 2600 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_10 434 3500) (Block.part data6_11 0 1584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 434 3500 (by decide +kernel)) (Block.ok.part holds6_11 0 1584 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_8 3257 677) (Block.add data6_9 (Block.part data6_10 0 434)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 3257 677 (by decide +kernel)) (Block.ok.add holds6_9 (Block.ok.part holds6_10 0 434 (by decide +kernel))))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 2060 1874) (Block.part data6_8 0 3257))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 2060 1874 (by decide +kernel)) (Block.ok.part holds6_8 0 3257 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_6 930 3004) (Block.part data6_7 0 2060))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 930 3004 (by decide +kernel)) (Block.ok.part holds6_7 0 2060 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 3871 63) (Block.add data6_5 (Block.part data6_6 0 930)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3871 63 (by decide +kernel)) (Block.ok.add holds6_5 (Block.ok.part holds6_6 0 930 (by decide +kernel))))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 2905 1029) (Block.part data6_4 0 3871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 2905 1029 (by decide +kernel)) (Block.ok.part holds6_4 0 3871 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1893 2041) (Block.part data6_3 0 2905))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1893 2041 (by decide +kernel)) (Block.ok.part holds6_3 0 2905 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 943 2991) (Block.part data6_2 0 1893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 943 2991 (by decide +kernel)) (Block.ok.part holds6_2 0 1893 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 943 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_22 2976 945) data5_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 2976 945 (by decide +kernel)) holds5_23)

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_21 2100 1822) (Block.part data5_22 0 2976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 2100 1822 (by decide +kernel)) (Block.ok.part holds5_22 0 2976 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_20 1085 2836) (Block.part data5_21 0 2100))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 1085 2836 (by decide +kernel)) (Block.ok.part holds5_21 0 2100 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_18 3773 148) (Block.add data5_19 (Block.part data5_20 0 1085)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 3773 148 (by decide +kernel)) (Block.ok.add holds5_19 (Block.ok.part holds5_20 0 1085 (by decide +kernel))))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_17 2528 1394) (Block.part data5_18 0 3773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 2528 1394 (by decide +kernel)) (Block.ok.part holds5_18 0 3773 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_16 1298 2623) (Block.part data5_17 0 2528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 1298 2623 (by decide +kernel)) (Block.ok.part holds5_17 0 2528 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_15 217 3705) (Block.part data5_16 0 1298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 217 3705 (by decide +kernel)) (Block.ok.part holds5_16 0 1298 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 3029 893) (Block.add data5_14 (Block.part data5_15 0 217)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 3029 893 (by decide +kernel)) (Block.ok.add holds5_14 (Block.ok.part holds5_15 0 217 (by decide +kernel))))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 1822 2099) (Block.part data5_13 0 3029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 1822 2099 (by decide +kernel)) (Block.ok.part holds5_13 0 3029 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 816 3105) (Block.part data5_12 0 1822))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 816 3105 (by decide +kernel)) (Block.ok.part holds5_12 0 1822 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 3832 89) (Block.add data5_10 (Block.part data5_11 0 816)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3832 89 (by decide +kernel)) (Block.ok.add holds5_10 (Block.ok.part holds5_11 0 816 (by decide +kernel))))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 2894 1028) (Block.part data5_9 0 3832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2894 1028 (by decide +kernel)) (Block.ok.part holds5_9 0 3832 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 1617 2304) (Block.part data5_8 0 2894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1617 2304 (by decide +kernel)) (Block.ok.part holds5_8 0 2894 (by decide +kernel)))
