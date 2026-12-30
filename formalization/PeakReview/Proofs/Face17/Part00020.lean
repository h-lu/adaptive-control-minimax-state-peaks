module

public import PeakReview.Proofs.Face17.Part00013

/-! Terminal root 17. The kernel checks every transition on 155,635 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face17
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds33_13 : Block.ok 17 data33_13 :=
  Block.pass (b := (Block.add (Block.part data34_11 3295 165) (Block.part data34_12 0 2670))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_11 3295 165 (by decide +kernel)) (Block.ok.part holds34_12 0 2670 (by decide +kernel)))

theorem holds33_12 : Block.ok 17 data33_12 :=
  Block.pass (b := (Block.part data34_11 321 2974)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_11 321 2974 (by decide +kernel))

theorem holds33_11 : Block.ok 17 data33_11 :=
  Block.pass (b := (Block.add (Block.part data34_10 670 2789) (Block.part data34_11 0 321))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_10 670 2789 (by decide +kernel)) (Block.ok.part holds34_11 0 321 (by decide +kernel)))

theorem holds33_10 : Block.ok 17 data33_10 :=
  Block.pass (b := (Block.add (Block.part data34_9 903 2557) (Block.part data34_10 0 670))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_9 903 2557 (by decide +kernel)) (Block.ok.part holds34_10 0 670 (by decide +kernel)))

theorem holds33_9 : Block.ok 17 data33_9 :=
  Block.pass (b := (Block.add (Block.part data34_8 1075 2384) (Block.part data34_9 0 903))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_8 1075 2384 (by decide +kernel)) (Block.ok.part holds34_9 0 903 (by decide +kernel)))

theorem holds33_8 : Block.ok 17 data33_8 :=
  Block.pass (b := (Block.add (Block.part data34_7 1108 2352) (Block.part data34_8 0 1075))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_7 1108 2352 (by decide +kernel)) (Block.ok.part holds34_8 0 1075 (by decide +kernel)))

theorem holds33_7 : Block.ok 17 data33_7 :=
  Block.pass (b := (Block.add (Block.part data34_6 1304 2156) (Block.part data34_7 0 1108))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_6 1304 2156 (by decide +kernel)) (Block.ok.part holds34_7 0 1108 (by decide +kernel)))

theorem holds33_6 : Block.ok 17 data33_6 :=
  Block.pass (b := (Block.add (Block.part data34_5 1807 1652) (Block.part data34_6 0 1304))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_5 1807 1652 (by decide +kernel)) (Block.ok.part holds34_6 0 1304 (by decide +kernel)))

theorem holds33_5 : Block.ok 17 data33_5 :=
  Block.pass (b := (Block.add (Block.part data34_4 2294 1166) (Block.part data34_5 0 1807))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_4 2294 1166 (by decide +kernel)) (Block.ok.part holds34_5 0 1807 (by decide +kernel)))

theorem holds33_4 : Block.ok 17 data33_4 :=
  Block.pass (b := (Block.add (Block.part data34_3 2782 678) (Block.part data34_4 0 2294))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_3 2782 678 (by decide +kernel)) (Block.ok.part holds34_4 0 2294 (by decide +kernel)))

theorem holds33_3 : Block.ok 17 data33_3 :=
  Block.pass (b := (Block.add (Block.part data34_2 2901 558) (Block.part data34_3 0 2782))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_2 2901 558 (by decide +kernel)) (Block.ok.part holds34_3 0 2782 (by decide +kernel)))

theorem holds33_2 : Block.ok 17 data33_2 :=
  Block.pass (b := (Block.add (Block.part data34_1 2808 652) (Block.part data34_2 0 2901))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_1 2808 652 (by decide +kernel)) (Block.ok.part holds34_2 0 2901 (by decide +kernel)))

theorem holds33_1 : Block.ok 17 data33_1 :=
  Block.pass (b := (Block.add (Block.part data34_0 2873 586) (Block.part data34_1 0 2808))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_0 2873 586 (by decide +kernel)) (Block.ok.part holds34_1 0 2808 (by decide +kernel)))

theorem holds33_0 : Block.ok 17 data33_0 :=
  Block.pass (b := (Block.part data34_0 0 2873)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_0 0 2873 (by decide +kernel))

theorem holds32_19 : Block.ok 17 data32_19 :=
  Block.pass (b := (Block.part data33_17 1150 2305)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_17 1150 2305 (by decide +kernel))

theorem holds32_18 : Block.ok 17 data32_18 :=
  Block.pass (b := (Block.add (Block.part data33_16 1783 1671) (Block.part data33_17 0 1150))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_16 1783 1671 (by decide +kernel)) (Block.ok.part holds33_17 0 1150 (by decide +kernel)))

theorem holds32_17 : Block.ok 17 data32_17 :=
  Block.pass (b := (Block.add (Block.part data33_15 2262 1192) (Block.part data33_16 0 1783))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_15 2262 1192 (by decide +kernel)) (Block.ok.part holds33_16 0 1783 (by decide +kernel)))

theorem holds32_16 : Block.ok 17 data32_16 :=
  Block.pass (b := (Block.add (Block.part data33_14 2701 753) (Block.part data33_15 0 2262))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_14 2701 753 (by decide +kernel)) (Block.ok.part holds33_15 0 2262 (by decide +kernel)))

theorem holds32_15 : Block.ok 17 data32_15 :=
  Block.pass (b := (Block.add (Block.part data33_13 2915 539) (Block.part data33_14 0 2701))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_13 2915 539 (by decide +kernel)) (Block.ok.part holds33_14 0 2701 (by decide +kernel)))

theorem holds32_14 : Block.ok 17 data32_14 :=
  Block.pass (b := (Block.add (Block.part data33_12 3343 111) (Block.part data33_13 0 2915))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_12 3343 111 (by decide +kernel)) (Block.ok.part holds33_13 0 2915 (by decide +kernel)))

theorem holds32_13 : Block.ok 17 data32_13 :=
  Block.pass (b := (Block.part data33_12 454 2889)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_12 454 2889 (by decide +kernel))

theorem holds32_12 : Block.ok 17 data32_12 :=
  Block.pass (b := (Block.add (Block.part data33_11 1086 2368) (Block.part data33_12 0 454))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_11 1086 2368 (by decide +kernel)) (Block.ok.part holds33_12 0 454 (by decide +kernel)))

theorem holds32_11 : Block.ok 17 data32_11 :=
  Block.pass (b := (Block.add (Block.part data33_10 1423 2031) (Block.part data33_11 0 1086))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_10 1423 2031 (by decide +kernel)) (Block.ok.part holds33_11 0 1086 (by decide +kernel)))

theorem holds32_10 : Block.ok 17 data32_10 :=
  Block.pass (b := (Block.add (Block.part data33_9 1601 1853) (Block.part data33_10 0 1423))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_9 1601 1853 (by decide +kernel)) (Block.ok.part holds33_10 0 1423 (by decide +kernel)))

theorem holds32_9 : Block.ok 17 data32_9 :=
  Block.pass (b := (Block.add (Block.part data33_8 1656 1799) (Block.part data33_9 0 1601))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_8 1656 1799 (by decide +kernel)) (Block.ok.part holds33_9 0 1601 (by decide +kernel)))

theorem holds32_8 : Block.ok 17 data32_8 :=
  Block.pass (b := (Block.add (Block.part data33_7 1724 1730) (Block.part data33_8 0 1656))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_7 1724 1730 (by decide +kernel)) (Block.ok.part holds33_8 0 1656 (by decide +kernel)))

theorem holds32_7 : Block.ok 17 data32_7 :=
  Block.pass (b := (Block.add (Block.part data33_6 1932 1522) (Block.part data33_7 0 1724))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_6 1932 1522 (by decide +kernel)) (Block.ok.part holds33_7 0 1724 (by decide +kernel)))

theorem holds32_6 : Block.ok 17 data32_6 :=
  Block.pass (b := (Block.add (Block.part data33_5 2387 1067) (Block.part data33_6 0 1932))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_5 2387 1067 (by decide +kernel)) (Block.ok.part holds33_6 0 1932 (by decide +kernel)))

theorem holds32_5 : Block.ok 17 data32_5 :=
  Block.pass (b := (Block.add (Block.part data33_4 2822 632) (Block.part data33_5 0 2387))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_4 2822 632 (by decide +kernel)) (Block.ok.part holds33_5 0 2387 (by decide +kernel)))

theorem holds32_4 : Block.ok 17 data32_4 :=
  Block.pass (b := (Block.add (Block.part data33_3 3244 210) (Block.part data33_4 0 2822))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_3 3244 210 (by decide +kernel)) (Block.ok.part holds33_4 0 2822 (by decide +kernel)))

theorem holds32_3 : Block.ok 17 data32_3 :=
  Block.pass (b := (Block.add (Block.part data33_2 3361 93) (Block.part data33_3 0 3244))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_2 3361 93 (by decide +kernel)) (Block.ok.part holds33_3 0 3244 (by decide +kernel)))

theorem holds32_2 : Block.ok 17 data32_2 :=
  Block.pass (b := (Block.add (Block.part data33_1 3157 297) (Block.part data33_2 0 3361))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_1 3157 297 (by decide +kernel)) (Block.ok.part holds33_2 0 3361 (by decide +kernel)))

theorem holds32_1 : Block.ok 17 data32_1 :=
  Block.pass (b := (Block.add (Block.part data33_0 3078 376) (Block.part data33_1 0 3157))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_0 3078 376 (by decide +kernel)) (Block.ok.part holds33_1 0 3157 (by decide +kernel)))

theorem holds32_0 : Block.ok 17 data32_0 :=
  Block.pass (b := (Block.part data33_0 0 3078)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_0 0 3078 (by decide +kernel))

theorem holds31_22 : Block.ok 17 data31_22 :=
  Block.pass (b := (Block.part data32_19 1143 2431)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_19 1143 2431 (by decide +kernel))

theorem holds31_21 : Block.ok 17 data31_21 :=
  Block.pass (b := (Block.add (Block.part data32_18 1636 1938) (Block.part data32_19 0 1143))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_18 1636 1938 (by decide +kernel)) (Block.ok.part holds32_19 0 1143 (by decide +kernel)))

theorem holds31_20 : Block.ok 17 data31_20 :=
  Block.pass (b := (Block.add (Block.part data32_17 2035 1539) (Block.part data32_18 0 1636))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_17 2035 1539 (by decide +kernel)) (Block.ok.part holds32_18 0 1636 (by decide +kernel)))

theorem holds31_19 : Block.ok 17 data31_19 :=
  Block.pass (b := (Block.add (Block.part data32_16 2394 1179) (Block.part data32_17 0 2035))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_16 2394 1179 (by decide +kernel)) (Block.ok.part holds32_17 0 2035 (by decide +kernel)))

theorem holds31_18 : Block.ok 17 data31_18 :=
  Block.pass (b := (Block.add (Block.part data32_15 2688 886) (Block.part data32_16 0 2394))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_15 2688 886 (by decide +kernel)) (Block.ok.part holds32_16 0 2394 (by decide +kernel)))

theorem holds31_17 : Block.ok 17 data31_17 :=
  Block.pass (b := (Block.add (Block.part data32_14 3094 480) (Block.part data32_15 0 2688))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_14 3094 480 (by decide +kernel)) (Block.ok.part holds32_15 0 2688 (by decide +kernel)))

theorem holds31_16 : Block.ok 17 data31_16 :=
  Block.pass (b := (Block.part data32_14 128 2966)) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_14 128 2966 (by decide +kernel))

theorem holds31_15 : Block.ok 17 data31_15 :=
  Block.pass (b := (Block.add (Block.part data32_13 903 2671) (Block.part data32_14 0 128))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_13 903 2671 (by decide +kernel)) (Block.ok.part holds32_14 0 128 (by decide +kernel)))

theorem holds31_14 : Block.ok 17 data31_14 :=
  Block.pass (b := (Block.add (Block.part data32_12 1600 1973) (Block.part data32_13 0 903))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_12 1600 1973 (by decide +kernel)) (Block.ok.part holds32_13 0 903 (by decide +kernel)))

theorem holds31_13 : Block.ok 17 data31_13 :=
  Block.pass (b := (Block.add (Block.part data32_11 2019 1555) (Block.part data32_12 0 1600))) (boundary 17 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_11 2019 1555 (by decide +kernel)) (Block.ok.part holds32_12 0 1600 (by decide +kernel)))
