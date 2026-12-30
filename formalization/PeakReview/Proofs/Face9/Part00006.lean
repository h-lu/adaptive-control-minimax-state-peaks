module

public import PeakReview.Proofs.LaneFace
public import PeakReview.Proofs.Face9.Data

/-! Terminal root 9. The kernel checks every transition on 156,650 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Face9
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 9 := .inl (by decide)

theorem holds42_0 : Block.ok 9 data42_0 :=
  Block.pass (b := Block.empty) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds41_0 : Block.ok 9 data41_0 :=
  Block.pass (b := data42_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds42_0

theorem holds40_0 : Block.ok 9 data40_0 :=
  Block.pass (b := data41_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds41_0

theorem holds39_0 : Block.ok 9 data39_0 :=
  Block.pass (b := data40_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds40_0

theorem holds38_0 : Block.ok 9 data38_0 :=
  Block.pass (b := data39_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds39_0

theorem holds37_0 : Block.ok 9 data37_0 :=
  Block.pass (b := data38_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds38_0

theorem holds36_0 : Block.ok 9 data36_0 :=
  Block.pass (b := data37_0) (boundary 9 domain) domain
    (by decide +kernel)
    holds37_0

theorem holds35_1 : Block.ok 9 data35_1 :=
  Block.pass (b := (Block.part data36_0 1181 1128)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_0 1181 1128 (by decide +kernel))

theorem holds35_0 : Block.ok 9 data35_0 :=
  Block.pass (b := (Block.part data36_0 0 1181)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds36_0 0 1181 (by decide +kernel))

theorem holds34_1 : Block.ok 9 data34_1 :=
  Block.pass (b := (Block.part data35_1 154 1886)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds35_1 154 1886 (by decide +kernel))

theorem holds34_0 : Block.ok 9 data34_0 :=
  Block.pass (b := (Block.add data35_0 (Block.part data35_1 0 154))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add holds35_0 (Block.ok.part holds35_1 0 154 (by decide +kernel)))

theorem holds33_2 : Block.ok 9 data33_2 :=
  Block.pass (b := (Block.part data34_1 1328 1911)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_1 1328 1911 (by decide +kernel))

theorem holds33_1 : Block.ok 9 data33_1 :=
  Block.pass (b := (Block.add (Block.part data34_0 2414 824) (Block.part data34_1 0 1328))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds34_0 2414 824 (by decide +kernel)) (Block.ok.part holds34_1 0 1328 (by decide +kernel)))

theorem holds33_0 : Block.ok 9 data33_0 :=
  Block.pass (b := (Block.part data34_0 0 2414)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds34_0 0 2414 (by decide +kernel))

theorem holds32_4 : Block.ok 9 data32_4 :=
  Block.pass (b := (Block.part data33_2 1455 1860)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_2 1455 1860 (by decide +kernel))

theorem holds32_3 : Block.ok 9 data32_3 :=
  Block.pass (b := (Block.add (Block.part data33_1 2811 504) (Block.part data33_2 0 1455))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_1 2811 504 (by decide +kernel)) (Block.ok.part holds33_2 0 1455 (by decide +kernel)))

theorem holds32_2 : Block.ok 9 data32_2 :=
  Block.pass (b := (Block.part data33_1 946 1865)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_1 946 1865 (by decide +kernel))

theorem holds32_1 : Block.ok 9 data32_1 :=
  Block.pass (b := (Block.add (Block.part data33_0 2085 1230) (Block.part data33_1 0 946))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds33_0 2085 1230 (by decide +kernel)) (Block.ok.part holds33_1 0 946 (by decide +kernel)))

theorem holds32_0 : Block.ok 9 data32_0 :=
  Block.pass (b := (Block.part data33_0 0 2085)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds33_0 0 2085 (by decide +kernel))

theorem holds31_5 : Block.ok 9 data31_5 :=
  Block.pass (b := (Block.part data32_4 554 2365)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_4 554 2365 (by decide +kernel))

theorem holds31_4 : Block.ok 9 data31_4 :=
  Block.pass (b := (Block.add (Block.part data32_3 1171 1748) (Block.part data32_4 0 554))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_3 1171 1748 (by decide +kernel)) (Block.ok.part holds32_4 0 554 (by decide +kernel)))

theorem holds31_3 : Block.ok 9 data31_3 :=
  Block.pass (b := (Block.add (Block.part data32_2 1939 979) (Block.part data32_3 0 1171))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_2 1939 979 (by decide +kernel)) (Block.ok.part holds32_3 0 1171 (by decide +kernel)))

theorem holds31_2 : Block.ok 9 data31_2 :=
  Block.pass (b := (Block.add (Block.part data32_1 2568 351) (Block.part data32_2 0 1939))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_1 2568 351 (by decide +kernel)) (Block.ok.part holds32_2 0 1939 (by decide +kernel)))

theorem holds31_1 : Block.ok 9 data31_1 :=
  Block.pass (b := (Block.add (Block.part data32_0 2727 191) (Block.part data32_1 0 2568))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds32_0 2727 191 (by decide +kernel)) (Block.ok.part holds32_1 0 2568 (by decide +kernel)))

theorem holds31_0 : Block.ok 9 data31_0 :=
  Block.pass (b := (Block.part data32_0 0 2727)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds32_0 0 2727 (by decide +kernel))

theorem holds30_6 : Block.ok 9 data30_6 :=
  Block.pass (b := (Block.part data31_5 334 2872)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_5 334 2872 (by decide +kernel))

theorem holds30_5 : Block.ok 9 data30_5 :=
  Block.pass (b := (Block.add (Block.part data31_4 802 2403) (Block.part data31_5 0 334))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_4 802 2403 (by decide +kernel)) (Block.ok.part holds31_5 0 334 (by decide +kernel)))

theorem holds30_4 : Block.ok 9 data30_4 :=
  Block.pass (b := (Block.add (Block.part data31_3 1217 1988) (Block.part data31_4 0 802))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_3 1217 1988 (by decide +kernel)) (Block.ok.part holds31_4 0 802 (by decide +kernel)))

theorem holds30_3 : Block.ok 9 data30_3 :=
  Block.pass (b := (Block.add (Block.part data31_2 1821 1385) (Block.part data31_3 0 1217))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_2 1821 1385 (by decide +kernel)) (Block.ok.part holds31_3 0 1217 (by decide +kernel)))

theorem holds30_2 : Block.ok 9 data30_2 :=
  Block.pass (b := (Block.add (Block.part data31_1 2267 938) (Block.part data31_2 0 1821))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_1 2267 938 (by decide +kernel)) (Block.ok.part holds31_2 0 1821 (by decide +kernel)))

theorem holds30_1 : Block.ok 9 data30_1 :=
  Block.pass (b := (Block.add (Block.part data31_0 2499 706) (Block.part data31_1 0 2267))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds31_0 2499 706 (by decide +kernel)) (Block.ok.part holds31_1 0 2267 (by decide +kernel)))

theorem holds30_0 : Block.ok 9 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 2499)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 2499 (by decide +kernel))

theorem holds29_7 : Block.ok 9 data29_7 :=
  Block.pass (b := (Block.part data30_6 416 2944)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_6 416 2944 (by decide +kernel))

theorem holds29_6 : Block.ok 9 data29_6 :=
  Block.pass (b := (Block.add (Block.part data30_5 906 2454) (Block.part data30_6 0 416))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_5 906 2454 (by decide +kernel)) (Block.ok.part holds30_6 0 416 (by decide +kernel)))

theorem holds29_5 : Block.ok 9 data29_5 :=
  Block.pass (b := (Block.add (Block.part data30_4 1161 2199) (Block.part data30_5 0 906))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_4 1161 2199 (by decide +kernel)) (Block.ok.part holds30_5 0 906 (by decide +kernel)))

theorem holds29_4 : Block.ok 9 data29_4 :=
  Block.pass (b := (Block.add (Block.part data30_3 1617 1742) (Block.part data30_4 0 1161))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_3 1617 1742 (by decide +kernel)) (Block.ok.part holds30_4 0 1161 (by decide +kernel)))

theorem holds29_3 : Block.ok 9 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_2 2119 1241) (Block.part data30_3 0 1617))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_2 2119 1241 (by decide +kernel)) (Block.ok.part holds30_3 0 1617 (by decide +kernel)))

theorem holds29_2 : Block.ok 9 data29_2 :=
  Block.pass (b := (Block.add (Block.part data30_1 2455 905) (Block.part data30_2 0 2119))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 2455 905 (by decide +kernel)) (Block.ok.part holds30_2 0 2119 (by decide +kernel)))

theorem holds29_1 : Block.ok 9 data29_1 :=
  Block.pass (b := (Block.add (Block.part data30_0 2885 474) (Block.part data30_1 0 2455))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 2885 474 (by decide +kernel)) (Block.ok.part holds30_1 0 2455 (by decide +kernel)))

theorem holds29_0 : Block.ok 9 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 2885)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 2885 (by decide +kernel))

theorem holds28_7 : Block.ok 9 data28_7 :=
  Block.pass (b := (Block.part data29_7 22 3153)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_7 22 3153 (by decide +kernel))

theorem holds28_6 : Block.ok 9 data28_6 :=
  Block.pass (b := (Block.add (Block.part data29_5 3075 100) (Block.add data29_6 (Block.part data29_7 0 22)))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_5 3075 100 (by decide +kernel)) (Block.ok.add holds29_6 (Block.ok.part holds29_7 0 22 (by decide +kernel))))

theorem holds28_5 : Block.ok 9 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_4 2957 218) (Block.part data29_5 0 3075))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_4 2957 218 (by decide +kernel)) (Block.ok.part holds29_5 0 3075 (by decide +kernel)))

theorem holds28_4 : Block.ok 9 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_3 3013 162) (Block.part data29_4 0 2957))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 3013 162 (by decide +kernel)) (Block.ok.part holds29_4 0 2957 (by decide +kernel)))

theorem holds28_3 : Block.ok 9 data28_3 :=
  Block.pass (b := (Block.add (Block.part data29_2 3054 121) (Block.part data29_3 0 3013))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 3054 121 (by decide +kernel)) (Block.ok.part holds29_3 0 3013 (by decide +kernel)))

theorem holds28_2 : Block.ok 9 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_1 3002 173) (Block.part data29_2 0 3054))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 3002 173 (by decide +kernel)) (Block.ok.part holds29_2 0 3054 (by decide +kernel)))

theorem holds28_1 : Block.ok 9 data28_1 :=
  Block.pass (b := (Block.part data29_1 46 2956)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_1 46 2956 (by decide +kernel))

theorem holds28_0 : Block.ok 9 data28_0 :=
  Block.pass (b := (Block.add data29_0 (Block.part data29_1 0 46))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add holds29_0 (Block.ok.part holds29_1 0 46 (by decide +kernel)))

theorem holds27_6 : Block.ok 9 data27_6 :=
  Block.pass (b := (Block.add (Block.part data28_6 2821 350) data28_7)) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 2821 350 (by decide +kernel)) holds28_7)

theorem holds27_5 : Block.ok 9 data27_5 :=
  Block.pass (b := (Block.add (Block.part data28_5 2157 1015) (Block.part data28_6 0 2821))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 2157 1015 (by decide +kernel)) (Block.ok.part holds28_6 0 2821 (by decide +kernel)))

theorem holds27_4 : Block.ok 9 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_4 1522 1649) (Block.part data28_5 0 2157))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 1522 1649 (by decide +kernel)) (Block.ok.part holds28_5 0 2157 (by decide +kernel)))

theorem holds27_3 : Block.ok 9 data27_3 :=
  Block.pass (b := (Block.add (Block.part data28_3 989 2183) (Block.part data28_4 0 1522))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 989 2183 (by decide +kernel)) (Block.ok.part holds28_4 0 1522 (by decide +kernel)))

theorem holds27_2 : Block.ok 9 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_2 437 2734) (Block.part data28_3 0 989))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 437 2734 (by decide +kernel)) (Block.ok.part holds28_3 0 989 (by decide +kernel)))

theorem holds27_1 : Block.ok 9 data27_1 :=
  Block.pass (b := (Block.add (Block.part data28_1 62 3110) (Block.part data28_2 0 437))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 62 3110 (by decide +kernel)) (Block.ok.part holds28_2 0 437 (by decide +kernel)))

theorem holds27_0 : Block.ok 9 data27_0 :=
  Block.pass (b := (Block.add data28_0 (Block.part data28_1 0 62))) (boundary 9 domain) domain
    (by decide +kernel)
    (Block.ok.add holds28_0 (Block.ok.part holds28_1 0 62 (by decide +kernel)))
