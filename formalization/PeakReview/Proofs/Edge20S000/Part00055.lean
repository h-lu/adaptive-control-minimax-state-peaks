module

public import PeakReview.Proofs.Edge20S000.Part00048

/-! Terminal root 20. The kernel checks every transition on 158,637 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S000
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_13 1742 2108) (Block.part data9_14 0 2093))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1742 2108 (by decide +kernel)) (Block.ok.part holds9_14 0 2093 (by decide +kernel)))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_12 1339 2511) (Block.part data9_13 0 1742))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 1339 2511 (by decide +kernel)) (Block.ok.part holds9_13 0 1742 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_11 902 2948) (Block.part data9_12 0 1339))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 902 2948 (by decide +kernel)) (Block.ok.part holds9_12 0 1339 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_10 370 3480) (Block.part data9_11 0 902))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 370 3480 (by decide +kernel)) (Block.ok.part holds9_11 0 902 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_8 3739 111) (Block.add data9_9 (Block.part data9_10 0 370)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 3739 111 (by decide +kernel)) (Block.ok.add holds9_9 (Block.ok.part holds9_10 0 370 (by decide +kernel))))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_7 3267 583) (Block.part data9_8 0 3739))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 3267 583 (by decide +kernel)) (Block.ok.part holds9_8 0 3739 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_6 2757 1093) (Block.part data9_7 0 3267))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 2757 1093 (by decide +kernel)) (Block.ok.part holds9_7 0 3267 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_5 2219 1631) (Block.part data9_6 0 2757))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2219 1631 (by decide +kernel)) (Block.ok.part holds9_6 0 2757 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 1648 2202) (Block.part data9_5 0 2219))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 1648 2202 (by decide +kernel)) (Block.ok.part holds9_5 0 2219 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 1161 2689) (Block.part data9_4 0 1648))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1161 2689 (by decide +kernel)) (Block.ok.part holds9_4 0 1648 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 718 3132) (Block.part data9_3 0 1161))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 718 3132 (by decide +kernel)) (Block.ok.part holds9_3 0 1161 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 369 3481) (Block.part data9_2 0 718))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 369 3481 (by decide +kernel)) (Block.ok.part holds9_2 0 718 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 369))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 369 (by decide +kernel)))

theorem holds7_11 : Block.ok 20 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_14 2440 1353) data8_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2440 1353 (by decide +kernel)) holds8_15)

theorem holds7_10 : Block.ok 20 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_13 1114 2680) (Block.part data8_14 0 2440))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 1114 2680 (by decide +kernel)) (Block.ok.part holds8_14 0 2440 (by decide +kernel)))

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_11 3485 309) (Block.add data8_12 (Block.part data8_13 0 1114)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 3485 309 (by decide +kernel)) (Block.ok.add holds8_12 (Block.ok.part holds8_13 0 1114 (by decide +kernel))))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_10 2249 1544) (Block.part data8_11 0 3485))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2249 1544 (by decide +kernel)) (Block.ok.part holds8_11 0 3485 (by decide +kernel)))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_9 946 2848) (Block.part data8_10 0 2249))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 946 2848 (by decide +kernel)) (Block.ok.part holds8_10 0 2249 (by decide +kernel)))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_7 3395 398) (Block.add data8_8 (Block.part data8_9 0 946)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3395 398 (by decide +kernel)) (Block.ok.add holds8_8 (Block.ok.part holds8_9 0 946 (by decide +kernel))))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_6 2208 1586) (Block.part data8_7 0 3395))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2208 1586 (by decide +kernel)) (Block.ok.part holds8_7 0 3395 (by decide +kernel)))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_5 923 2870) (Block.part data8_6 0 2208))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 923 2870 (by decide +kernel)) (Block.ok.part holds8_6 0 2208 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_3 3459 334) (Block.add data8_4 (Block.part data8_5 0 923)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3459 334 (by decide +kernel)) (Block.ok.add holds8_4 (Block.ok.part holds8_5 0 923 (by decide +kernel))))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_2 2274 1520) (Block.part data8_3 0 3459))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2274 1520 (by decide +kernel)) (Block.ok.part holds8_3 0 3459 (by decide +kernel)))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1194 2599) (Block.part data8_2 0 2274))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1194 2599 (by decide +kernel)) (Block.ok.part holds8_2 0 2274 (by decide +kernel)))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1194))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1194 (by decide +kernel)))

theorem holds6_7 : Block.ok 20 data6_7 :=
  Block.pass (b := (Block.add (Block.part data7_10 1789 1964) data7_11)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 1789 1964 (by decide +kernel)) holds7_11)

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_8 3550 203) (Block.add data7_9 (Block.part data7_10 0 1789)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 3550 203 (by decide +kernel)) (Block.ok.add holds7_9 (Block.ok.part holds7_10 0 1789 (by decide +kernel))))

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_7 1716 2036) (Block.part data7_8 0 3550))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 1716 2036 (by decide +kernel)) (Block.ok.part holds7_8 0 3550 (by decide +kernel)))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_5 3577 176) (Block.add data7_6 (Block.part data7_7 0 1716)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3577 176 (by decide +kernel)) (Block.ok.add holds7_6 (Block.ok.part holds7_7 0 1716 (by decide +kernel))))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_4 1681 2071) (Block.part data7_5 0 3577))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1681 2071 (by decide +kernel)) (Block.ok.part holds7_5 0 3577 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 3576 176) (Block.add data7_3 (Block.part data7_4 0 1681)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3576 176 (by decide +kernel)) (Block.ok.add holds7_3 (Block.ok.part holds7_4 0 1681 (by decide +kernel))))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1717 2036) (Block.part data7_2 0 3576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1717 2036 (by decide +kernel)) (Block.ok.part holds7_2 0 3576 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1717))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1717 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_6 1514 2298) data6_7)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 1514 2298 (by decide +kernel)) holds6_7)

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_4 3039 773) (Block.add data6_5 (Block.part data6_6 0 1514)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 3039 773 (by decide +kernel)) (Block.ok.add holds6_5 (Block.ok.part holds6_6 0 1514 (by decide +kernel))))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_3 707 3106) (Block.part data6_4 0 3039))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 707 3106 (by decide +kernel)) (Block.ok.part holds6_4 0 3039 (by decide +kernel)))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 2259 1553) (Block.add data6_2 (Block.part data6_3 0 707)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2259 1553 (by decide +kernel)) (Block.ok.add holds6_2 (Block.ok.part holds6_3 0 707 (by decide +kernel))))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 2259))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 2259 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2917 1049) data5_4)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2917 1049 (by decide +kernel)) holds5_4)

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1932 2034) (Block.part data5_3 0 2917))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1932 2034 (by decide +kernel)) (Block.ok.part holds5_3 0 2917 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1020 2946) (Block.part data5_2 0 1932))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1020 2946 (by decide +kernel)) (Block.ok.part holds5_2 0 1932 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1020))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1020 (by decide +kernel)))
