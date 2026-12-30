module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S110S000.Data

/-! Terminal root 16. The kernel checks every transition on 162,554 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := data12_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds12_0

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := data11_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds11_0

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := data10_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds10_0

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.part data8_0 2984 776)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 2984 776 (by decide +kernel))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_0 2192 792)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 2192 792 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 844 1348)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 844 1348 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 844)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 844 (by decide +kernel))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_3 1851 1945)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 1851 1945 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.part data7_3 294 1557)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_3 294 1557 (by decide +kernel))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_2 2510 1285) (Block.part data7_3 0 294))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2510 1285 (by decide +kernel)) (Block.ok.part holds7_3 0 294 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.part data7_2 911 1599)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_2 911 1599 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_1 2756 1040) (Block.part data7_2 0 911))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2756 1040 (by decide +kernel)) (Block.ok.part holds7_2 0 911 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 553 2203)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 553 2203 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 2147 1648) (Block.part data7_1 0 553))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 2147 1648 (by decide +kernel)) (Block.ok.part holds7_1 0 553 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 2147)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 2147 (by decide +kernel))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.part data6_7 840 3033)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_7 840 3033 (by decide +kernel))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_6 2049 1823) (Block.part data6_7 0 840))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2049 1823 (by decide +kernel)) (Block.ok.part holds6_7 0 840 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_5 3330 543) (Block.part data6_6 0 2049))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3330 543 (by decide +kernel)) (Block.ok.part holds6_6 0 2049 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_5 767 2563)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 767 2563 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_4 1998 1874) (Block.part data6_5 0 767))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1998 1874 (by decide +kernel)) (Block.ok.part holds6_5 0 767 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_3 3072 801) (Block.part data6_4 0 1998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3072 801 (by decide +kernel)) (Block.ok.part holds6_4 0 1998 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_3 117 2955)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 117 2955 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 937 2935) (Block.part data6_3 0 117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 937 2935 (by decide +kernel)) (Block.ok.part holds6_3 0 117 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 1871 2002) (Block.part data6_2 0 937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1871 2002 (by decide +kernel)) (Block.ok.part holds6_2 0 937 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2814 1058) (Block.part data6_1 0 1871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2814 1058 (by decide +kernel)) (Block.ok.part holds6_1 0 1871 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2814)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2814 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_9 3102 659) data5_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3102 659 (by decide +kernel)) holds5_10)

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_8 2884 877) (Block.part data5_9 0 3102))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2884 877 (by decide +kernel)) (Block.ok.part holds5_9 0 3102 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_7 2811 950) (Block.part data5_8 0 2884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2811 950 (by decide +kernel)) (Block.ok.part holds5_8 0 2884 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_6 2852 909) (Block.part data5_7 0 2811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 2852 909 (by decide +kernel)) (Block.ok.part holds5_7 0 2811 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_5 2939 823) (Block.part data5_6 0 2852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2939 823 (by decide +kernel)) (Block.ok.part holds5_6 0 2852 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_4 3192 569) (Block.part data5_5 0 2939))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3192 569 (by decide +kernel)) (Block.ok.part holds5_5 0 2939 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 3146 615) (Block.part data5_4 0 3192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3146 615 (by decide +kernel)) (Block.ok.part holds5_4 0 3192 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 3083 678) (Block.part data5_3 0 3146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3083 678 (by decide +kernel)) (Block.ok.part holds5_3 0 3146 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 3137 624) (Block.part data5_2 0 3083))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 3137 624 (by decide +kernel)) (Block.ok.part holds5_2 0 3083 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3347 414) (Block.part data5_1 0 3137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3347 414 (by decide +kernel)) (Block.ok.part holds5_1 0 3137 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3347)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3347 (by decide +kernel))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_9 3396 515) data4_10)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3396 515 (by decide +kernel)) holds4_10)

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_8 3186 725) (Block.part data4_9 0 3396))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3186 725 (by decide +kernel)) (Block.ok.part holds4_9 0 3396 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_7 3135 777) (Block.part data4_8 0 3186))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3135 777 (by decide +kernel)) (Block.ok.part holds4_8 0 3186 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 3055 856) (Block.part data4_7 0 3135))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 3055 856 (by decide +kernel)) (Block.ok.part holds4_7 0 3135 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 3048 863) (Block.part data4_6 0 3055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 3048 863 (by decide +kernel)) (Block.ok.part holds4_6 0 3055 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 3175 736) (Block.part data4_5 0 3048))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3175 736 (by decide +kernel)) (Block.ok.part holds4_5 0 3048 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 3294 618) (Block.part data4_4 0 3175))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3294 618 (by decide +kernel)) (Block.ok.part holds4_4 0 3175 (by decide +kernel)))
