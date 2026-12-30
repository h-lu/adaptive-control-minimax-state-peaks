module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S020S001.Data

/-! Terminal root 16. The kernel checks every transition on 164,470 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S020S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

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

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.part data8_0 691 609)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 691 609 (by decide +kernel))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 691)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 691 (by decide +kernel))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.part data7_1 1922 287)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 1922 287 (by decide +kernel))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.part data7_1 721 1201)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_1 721 1201 (by decide +kernel))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 1464 745) (Block.part data7_1 0 721))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 1464 745 (by decide +kernel)) (Block.ok.part holds7_1 0 721 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 1464)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 1464 (by decide +kernel))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.part data6_3 2475 907)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 2475 907 (by decide +kernel))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_3 1586 889)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 1586 889 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.part data6_3 501 1085)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 501 1085 (by decide +kernel))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_2 2664 718) (Block.part data6_3 0 501))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2664 718 (by decide +kernel)) (Block.ok.part holds6_3 0 501 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_2 1111 1553)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_2 1111 1553 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_1 2614 768) (Block.part data6_2 0 1111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2614 768 (by decide +kernel)) (Block.ok.part holds6_2 0 1111 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.part data6_1 554 2060)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_1 554 2060 (by decide +kernel))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 1852 1529) (Block.part data6_1 0 554))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 1852 1529 (by decide +kernel)) (Block.ok.part holds6_1 0 554 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 1852)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 1852 (by decide +kernel))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.part data5_8 1443 2197)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_8 1443 2197 (by decide +kernel))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_7 2709 930) (Block.part data5_8 0 1443))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2709 930 (by decide +kernel)) (Block.ok.part holds5_8 0 1443 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.part data5_7 333 2376)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_7 333 2376 (by decide +kernel))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_6 1454 2185) (Block.part data5_7 0 333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1454 2185 (by decide +kernel)) (Block.ok.part holds5_7 0 333 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_5 2602 1037) (Block.part data5_6 0 1454))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 2602 1037 (by decide +kernel)) (Block.ok.part holds5_6 0 1454 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_4 3618 21) (Block.part data5_5 0 2602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3618 21 (by decide +kernel)) (Block.ok.part holds5_5 0 2602 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.part data5_4 778 2840)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_4 778 2840 (by decide +kernel))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_3 1316 2323) (Block.part data5_4 0 778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 1316 2323 (by decide +kernel)) (Block.ok.part holds5_4 0 778 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_2 1697 1942) (Block.part data5_3 0 1316))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1697 1942 (by decide +kernel)) (Block.ok.part holds5_3 0 1316 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_1 2317 1322) (Block.part data5_2 0 1697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 2317 1322 (by decide +kernel)) (Block.ok.part holds5_2 0 1697 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_0 3060 579) (Block.part data5_1 0 2317))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_0 3060 579 (by decide +kernel)) (Block.ok.part holds5_1 0 2317 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.part data5_0 0 3060)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds5_0 0 3060 (by decide +kernel))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.part data4_11 958 3073)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_11 958 3073 (by decide +kernel))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_10 1782 2249) (Block.part data4_11 0 958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 1782 2249 (by decide +kernel)) (Block.ok.part holds4_11 0 958 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_9 2426 1605) (Block.part data4_10 0 1782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2426 1605 (by decide +kernel)) (Block.ok.part holds4_10 0 1782 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_8 3055 976) (Block.part data4_9 0 2426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3055 976 (by decide +kernel)) (Block.ok.part holds4_9 0 2426 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_7 3742 289) (Block.part data4_8 0 3055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 3742 289 (by decide +kernel)) (Block.ok.part holds4_8 0 3055 (by decide +kernel)))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.part data4_7 452 3290)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_7 452 3290 (by decide +kernel))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_6 1149 2882) (Block.part data4_7 0 452))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 1149 2882 (by decide +kernel)) (Block.ok.part holds4_7 0 452 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_5 1859 2172) (Block.part data4_6 0 1149))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 1859 2172 (by decide +kernel)) (Block.ok.part holds4_6 0 1149 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_4 2310 1721) (Block.part data4_5 0 1859))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 2310 1721 (by decide +kernel)) (Block.ok.part holds4_5 0 1859 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_3 2823 1208) (Block.part data4_4 0 2310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2823 1208 (by decide +kernel)) (Block.ok.part holds4_4 0 2310 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_2 3080 951) (Block.part data4_3 0 2823))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 3080 951 (by decide +kernel)) (Block.ok.part holds4_3 0 2823 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_1 3567 464) (Block.part data4_2 0 3080))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 3567 464 (by decide +kernel)) (Block.ok.part holds4_2 0 3080 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_0 3934 96) (Block.part data4_1 0 3567))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_0 3934 96 (by decide +kernel)) (Block.ok.part holds4_1 0 3567 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.part data4_0 0 3934)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds4_0 0 3934 (by decide +kernel))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_12 3705 287) data3_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 3705 287 (by decide +kernel)) holds3_13)

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_11 3396 596) (Block.part data3_12 0 3705))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 3396 596 (by decide +kernel)) (Block.ok.part holds3_12 0 3705 (by decide +kernel)))
