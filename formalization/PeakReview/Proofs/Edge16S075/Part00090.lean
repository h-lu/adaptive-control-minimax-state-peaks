module

public import PeakReview.Proofs.Edge16S075.Part00083

/-! Terminal root 16. The kernel checks every transition on 162,680 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S075
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_16 2771 1160) (Block.add data15_17 (Block.part data15_18 0 388)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_16 2771 1160 (by decide +kernel)) (Block.ok.add holds15_17 (Block.ok.part holds15_18 0 388 (by decide +kernel))))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 1136 2795) (Block.part data15_16 0 2771))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 1136 2795 (by decide +kernel)) (Block.ok.part holds15_16 0 2771 (by decide +kernel)))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_13 3502 429) (Block.add data15_14 (Block.part data15_15 0 1136)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_13 3502 429 (by decide +kernel)) (Block.ok.add holds15_14 (Block.ok.part holds15_15 0 1136 (by decide +kernel))))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 1916 2015) (Block.part data15_13 0 3502))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 1916 2015 (by decide +kernel)) (Block.ok.part holds15_13 0 3502 (by decide +kernel)))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 422 3509) (Block.part data15_12 0 1916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 422 3509 (by decide +kernel)) (Block.ok.part holds15_12 0 1916 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 2807 1125) (Block.add data15_10 (Block.part data15_11 0 422)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 2807 1125 (by decide +kernel)) (Block.ok.add holds15_10 (Block.ok.part holds15_11 0 422 (by decide +kernel))))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 1350 2581) (Block.part data15_9 0 2807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 1350 2581 (by decide +kernel)) (Block.ok.part holds15_9 0 2807 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 3732 199) (Block.add data15_7 (Block.part data15_8 0 1350)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 3732 199 (by decide +kernel)) (Block.ok.add holds15_7 (Block.ok.part holds15_8 0 1350 (by decide +kernel))))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 2021 1910) (Block.part data15_6 0 3732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2021 1910 (by decide +kernel)) (Block.ok.part holds15_6 0 3732 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 501 3430) (Block.part data15_5 0 2021))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 501 3430 (by decide +kernel)) (Block.ok.part holds15_5 0 2021 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2849 1082) (Block.add data15_3 (Block.part data15_4 0 501)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2849 1082 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 501 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1387 2544) (Block.part data15_2 0 2849))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1387 2544 (by decide +kernel)) (Block.ok.part holds15_2 0 2849 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1387 (by decide +kernel)))

theorem holds13_14 : Block.ok 16 data13_14 :=
  Block.pass (b := (Block.add (Block.part data14_18 2778 1152) data14_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_18 2778 1152 (by decide +kernel)) holds14_19)

theorem holds13_13 : Block.ok 16 data13_13 :=
  Block.pass (b := (Block.add (Block.part data14_17 1610 2320) (Block.part data14_18 0 2778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_17 1610 2320 (by decide +kernel)) (Block.ok.part holds14_18 0 2778 (by decide +kernel)))

theorem holds13_12 : Block.ok 16 data13_12 :=
  Block.pass (b := (Block.add (Block.part data14_16 399 3531) (Block.part data14_17 0 1610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_16 399 3531 (by decide +kernel)) (Block.ok.part holds14_17 0 1610 (by decide +kernel)))

theorem holds13_11 : Block.ok 16 data13_11 :=
  Block.pass (b := (Block.add (Block.part data14_14 3168 762) (Block.add data14_15 (Block.part data14_16 0 399)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_14 3168 762 (by decide +kernel)) (Block.ok.add holds14_15 (Block.ok.part holds14_16 0 399 (by decide +kernel))))

theorem holds13_10 : Block.ok 16 data13_10 :=
  Block.pass (b := (Block.add (Block.part data14_13 1897 2033) (Block.part data14_14 0 3168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_13 1897 2033 (by decide +kernel)) (Block.ok.part holds14_14 0 3168 (by decide +kernel)))

theorem holds13_9 : Block.ok 16 data13_9 :=
  Block.pass (b := (Block.add (Block.part data14_12 552 3378) (Block.part data14_13 0 1897))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_12 552 3378 (by decide +kernel)) (Block.ok.part holds14_13 0 1897 (by decide +kernel)))

theorem holds13_8 : Block.ok 16 data13_8 :=
  Block.pass (b := (Block.add (Block.part data14_10 3173 756) (Block.add data14_11 (Block.part data14_12 0 552)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_10 3173 756 (by decide +kernel)) (Block.ok.add holds14_11 (Block.ok.part holds14_12 0 552 (by decide +kernel))))

theorem holds13_7 : Block.ok 16 data13_7 :=
  Block.pass (b := (Block.add (Block.part data14_9 1664 2266) (Block.part data14_10 0 3173))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_9 1664 2266 (by decide +kernel)) (Block.ok.part holds14_10 0 3173 (by decide +kernel)))

theorem holds13_6 : Block.ok 16 data13_6 :=
  Block.pass (b := (Block.add (Block.part data14_8 199 3731) (Block.part data14_9 0 1664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_8 199 3731 (by decide +kernel)) (Block.ok.part holds14_9 0 1664 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.add (Block.part data14_6 2640 1290) (Block.add data14_7 (Block.part data14_8 0 199)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_6 2640 1290 (by decide +kernel)) (Block.ok.add holds14_7 (Block.ok.part holds14_8 0 199 (by decide +kernel))))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_5 1204 2725) (Block.part data14_6 0 2640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_5 1204 2725 (by decide +kernel)) (Block.ok.part holds14_6 0 2640 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 3793 137) (Block.add data14_4 (Block.part data14_5 0 1204)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 3793 137 (by decide +kernel)) (Block.ok.add holds14_4 (Block.ok.part holds14_5 0 1204 (by decide +kernel))))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 2423 1507) (Block.part data14_3 0 3793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 2423 1507 (by decide +kernel)) (Block.ok.part holds14_3 0 3793 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 1098 2832) (Block.part data14_2 0 2423))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 1098 2832 (by decide +kernel)) (Block.ok.part holds14_2 0 2423 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 1098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 1098 (by decide +kernel)))

theorem holds12_11 : Block.ok 16 data12_11 :=
  Block.pass (b := (Block.add (Block.part data13_13 2871 975) data13_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_13 2871 975 (by decide +kernel)) holds13_14)

theorem holds12_10 : Block.ok 16 data12_10 :=
  Block.pass (b := (Block.add (Block.part data13_12 1956 1889) (Block.part data13_13 0 2871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_12 1956 1889 (by decide +kernel)) (Block.ok.part holds13_13 0 2871 (by decide +kernel)))

theorem holds12_9 : Block.ok 16 data12_9 :=
  Block.pass (b := (Block.add (Block.part data13_11 1045 2801) (Block.part data13_12 0 1956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_11 1045 2801 (by decide +kernel)) (Block.ok.part holds13_12 0 1956 (by decide +kernel)))

theorem holds12_8 : Block.ok 16 data12_8 :=
  Block.pass (b := (Block.add (Block.part data13_10 90 3756) (Block.part data13_11 0 1045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_10 90 3756 (by decide +kernel)) (Block.ok.part holds13_11 0 1045 (by decide +kernel)))

theorem holds12_7 : Block.ok 16 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_8 3005 841) (Block.add data13_9 (Block.part data13_10 0 90)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 3005 841 (by decide +kernel)) (Block.ok.add holds13_9 (Block.ok.part holds13_10 0 90 (by decide +kernel))))

theorem holds12_6 : Block.ok 16 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_7 2143 1703) (Block.part data13_8 0 3005))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_7 2143 1703 (by decide +kernel)) (Block.ok.part holds13_8 0 3005 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 1203 2642) (Block.part data13_7 0 2143))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 1203 2642 (by decide +kernel)) (Block.ok.part holds13_7 0 2143 (by decide +kernel)))

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_5 178 3668) (Block.part data13_6 0 1203))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 178 3668 (by decide +kernel)) (Block.ok.part holds13_6 0 1203 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_3 2999 846) (Block.add data13_4 (Block.part data13_5 0 178)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 2999 846 (by decide +kernel)) (Block.ok.add holds13_4 (Block.ok.part holds13_5 0 178 (by decide +kernel))))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 1959 1887) (Block.part data13_3 0 2999))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 1959 1887 (by decide +kernel)) (Block.ok.part holds13_3 0 2999 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 940 2906) (Block.part data13_2 0 1959))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 940 2906 (by decide +kernel)) (Block.ok.part holds13_2 0 1959 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 940))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 940 (by decide +kernel)))

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.part data12_11 30 3841)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_11 30 3841 (by decide +kernel))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_9 3803 67) (Block.add data12_10 (Block.part data12_11 0 30)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 3803 67 (by decide +kernel)) (Block.ok.add holds12_10 (Block.ok.part holds12_11 0 30 (by decide +kernel))))
