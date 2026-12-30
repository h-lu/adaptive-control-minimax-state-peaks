module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S106S005.Data

/-! Terminal root 16. The kernel checks every transition on 160,959 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S106S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := data9_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds9_0

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := data8_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds8_0

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.part data7_0 1346 869)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 1346 869 (by decide +kernel))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1346)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1346 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.part data6_1 1928 1484)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 1928 1484 (by decide +kernel))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 242 1686)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 242 1686 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1985 1426) (Block.part data6_1 0 242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1985 1426 (by decide +kernel)) (Block.ok.part holds6_1 0 242 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1985)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1985 (by decide +kernel))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.part data5_3 1743 2130)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_3 1743 2130 (by decide +kernel))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_2 3697 176) (Block.part data5_3 0 1743))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 3697 176 (by decide +kernel)) (Block.ok.part holds5_3 0 1743 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.part data5_2 1436 2261)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_2 1436 2261 (by decide +kernel))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_1 2971 902) (Block.part data5_2 0 1436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2971 902 (by decide +kernel)) (Block.ok.part holds5_2 0 1436 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.part data5_1 694 2277)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_1 694 2277 (by decide +kernel))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 2231 1641) (Block.part data5_1 0 694))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 2231 1641 (by decide +kernel)) (Block.ok.part holds5_1 0 694 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 2231)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 2231 (by decide +kernel))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.part data4_6 1316 2417)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_6 1316 2417 (by decide +kernel))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_5 2817 916) (Block.part data4_6 0 1316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2817 916 (by decide +kernel)) (Block.ok.part holds4_6 0 1316 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_5 514 2303)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_5 514 2303 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_4 1935 1798) (Block.part data4_5 0 514))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1935 1798 (by decide +kernel)) (Block.ok.part holds4_5 0 514 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_3 3331 402) (Block.part data4_4 0 1935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 3331 402 (by decide +kernel)) (Block.ok.part holds4_4 0 1935 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.part data4_3 941 2390)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_3 941 2390 (by decide +kernel))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_2 2489 1244) (Block.part data4_3 0 941))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2489 1244 (by decide +kernel)) (Block.ok.part holds4_3 0 941 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.part data4_2 133 2356)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_2 133 2356 (by decide +kernel))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 1315 2418) (Block.part data4_2 0 133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1315 2418 (by decide +kernel)) (Block.ok.part holds4_2 0 133 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 2446 1287) (Block.part data4_1 0 1315))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 2446 1287 (by decide +kernel)) (Block.ok.part holds4_1 0 1315 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 2446)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 2446 (by decide +kernel))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.part data3_10 1066 2868)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_10 1066 2868 (by decide +kernel))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_9 2279 1654) (Block.part data3_10 0 1066))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_9 2279 1654 (by decide +kernel)) (Block.ok.part holds3_10 0 1066 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_8 3541 392) (Block.part data3_9 0 2279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3541 392 (by decide +kernel)) (Block.ok.part holds3_9 0 2279 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.part data3_8 735 2806)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_8 735 2806 (by decide +kernel))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_7 1784 2149) (Block.part data3_8 0 735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 1784 2149 (by decide +kernel)) (Block.ok.part holds3_8 0 735 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_6 2896 1037) (Block.part data3_7 0 1784))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2896 1037 (by decide +kernel)) (Block.ok.part holds3_7 0 1784 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.part data3_6 69 2827)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_6 69 2827 (by decide +kernel))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_5 916 3017) (Block.part data3_6 0 69))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 916 3017 (by decide +kernel)) (Block.ok.part holds3_6 0 69 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_4 1949 1984) (Block.part data3_5 0 916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1949 1984 (by decide +kernel)) (Block.ok.part holds3_5 0 916 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_3 2959 974) (Block.part data3_4 0 1949))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 2959 974 (by decide +kernel)) (Block.ok.part holds3_4 0 1949 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.part data3_3 4 2955)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_3 4 2955 (by decide +kernel))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_2 982 2951) (Block.part data3_3 0 4))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 982 2951 (by decide +kernel)) (Block.ok.part holds3_3 0 4 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_1 2075 1858) (Block.part data3_2 0 982))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 2075 1858 (by decide +kernel)) (Block.ok.part holds3_2 0 982 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_0 2976 957) (Block.part data3_1 0 2075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_0 2976 957 (by decide +kernel)) (Block.ok.part holds3_1 0 2075 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 2976)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 2976 (by decide +kernel))

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_13 3640 203) data2_14)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3640 203 (by decide +kernel)) holds2_14)

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_12 3538 306) (Block.part data2_13 0 3640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 3538 306 (by decide +kernel)) (Block.ok.part holds2_13 0 3640 (by decide +kernel)))
