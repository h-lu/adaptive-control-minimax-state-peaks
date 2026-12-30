module

public import PeakReview.Proofs.Edge16S104S011.Part00006

/-! Terminal root 16. The kernel checks every transition on 163,732 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_8 3063 941) (Block.part data10_9 0 1140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3063 941 (by decide +kernel)) (Block.ok.part holds10_9 0 1140 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.part data10_8 720 2343)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_8 720 2343 (by decide +kernel))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_7 2422 1583) (Block.part data10_8 0 720))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 2422 1583 (by decide +kernel)) (Block.ok.part holds10_8 0 720 (by decide +kernel)))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.part data10_7 217 2205)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_7 217 2205 (by decide +kernel))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_6 1946 2058) (Block.part data10_7 0 217))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 1946 2058 (by decide +kernel)) (Block.ok.part holds10_7 0 217 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_5 3659 346) (Block.part data10_6 0 1946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3659 346 (by decide +kernel)) (Block.ok.part holds10_6 0 1946 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_5 1307 2352)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_5 1307 2352 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_4 2849 1155) (Block.part data10_5 0 1307))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 2849 1155 (by decide +kernel)) (Block.ok.part holds10_5 0 1307 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.part data10_4 403 2446)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 403 2446 (by decide +kernel))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_3 2134 1871) (Block.part data10_4 0 403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 2134 1871 (by decide +kernel)) (Block.ok.part holds10_4 0 403 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_2 3780 224) (Block.part data10_3 0 2134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3780 224 (by decide +kernel)) (Block.ok.part holds10_3 0 2134 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.part data10_2 1197 2583)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 1197 2583 (by decide +kernel))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_1 2811 1194) (Block.part data10_2 0 1197))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 2811 1194 (by decide +kernel)) (Block.ok.part holds10_2 0 1197 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.part data10_1 391 2420)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_1 391 2420 (by decide +kernel))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2093 1911) (Block.part data10_1 0 391))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2093 1911 (by decide +kernel)) (Block.ok.part holds10_1 0 391 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2093)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2093 (by decide +kernel))

theorem holds8_32 : Block.ok 16 data8_32 :=
  Block.pass (b := (Block.part data9_23 1022 2854)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_23 1022 2854 (by decide +kernel))

theorem holds8_31 : Block.ok 16 data8_31 :=
  Block.pass (b := (Block.add (Block.part data9_22 2137 1738) (Block.part data9_23 0 1022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_22 2137 1738 (by decide +kernel)) (Block.ok.part holds9_23 0 1022 (by decide +kernel)))

theorem holds8_30 : Block.ok 16 data8_30 :=
  Block.pass (b := (Block.add (Block.part data9_21 3291 584) (Block.part data9_22 0 2137))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 3291 584 (by decide +kernel)) (Block.ok.part holds9_22 0 2137 (by decide +kernel)))

theorem holds8_29 : Block.ok 16 data8_29 :=
  Block.pass (b := (Block.part data9_21 445 2846)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_21 445 2846 (by decide +kernel))

theorem holds8_28 : Block.ok 16 data8_28 :=
  Block.pass (b := (Block.add (Block.part data9_20 1572 2303) (Block.part data9_21 0 445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 1572 2303 (by decide +kernel)) (Block.ok.part holds9_21 0 445 (by decide +kernel)))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.add (Block.part data9_19 2814 1062) (Block.part data9_20 0 1572))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 2814 1062 (by decide +kernel)) (Block.ok.part holds9_20 0 1572 (by decide +kernel)))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.part data9_19 185 2629)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_19 185 2629 (by decide +kernel))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.add (Block.part data9_18 1485 2390) (Block.part data9_19 0 185))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 1485 2390 (by decide +kernel)) (Block.ok.part holds9_19 0 185 (by decide +kernel)))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_17 2533 1342) (Block.part data9_18 0 1485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 2533 1342 (by decide +kernel)) (Block.ok.part holds9_18 0 1485 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.add (Block.part data9_16 3508 367) (Block.part data9_17 0 2533))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 3508 367 (by decide +kernel)) (Block.ok.part holds9_17 0 2533 (by decide +kernel)))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.part data9_16 521 2987)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_16 521 2987 (by decide +kernel))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_15 1367 2508) (Block.part data9_16 0 521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 1367 2508 (by decide +kernel)) (Block.ok.part holds9_16 0 521 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_14 2312 1564) (Block.part data9_15 0 1367))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2312 1564 (by decide +kernel)) (Block.ok.part holds9_15 0 1367 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_13 3214 661) (Block.part data9_14 0 2312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 3214 661 (by decide +kernel)) (Block.ok.part holds9_14 0 2312 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.part data9_13 262 2952)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_13 262 2952 (by decide +kernel))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_12 1154 2721) (Block.part data9_13 0 262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 1154 2721 (by decide +kernel)) (Block.ok.part holds9_13 0 262 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_11 2022 1853) (Block.part data9_12 0 1154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2022 1853 (by decide +kernel)) (Block.ok.part holds9_12 0 1154 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_10 2831 1044) (Block.part data9_11 0 2022))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 2831 1044 (by decide +kernel)) (Block.ok.part holds9_11 0 2022 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_9 3609 267) (Block.part data9_10 0 2831))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3609 267 (by decide +kernel)) (Block.ok.part holds9_10 0 2831 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.part data9_9 772 2837)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_9 772 2837 (by decide +kernel))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_8 1834 2041) (Block.part data9_9 0 772))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1834 2041 (by decide +kernel)) (Block.ok.part holds9_9 0 772 (by decide +kernel)))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_7 2958 917) (Block.part data9_8 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2958 917 (by decide +kernel)) (Block.ok.part holds9_8 0 1834 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.part data9_7 165 2793)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_7 165 2793 (by decide +kernel))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_6 1246 2629) (Block.part data9_7 0 165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1246 2629 (by decide +kernel)) (Block.ok.part holds9_7 0 165 (by decide +kernel)))

theorem holds8_8 : Block.ok 16 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_5 2276 1599) (Block.part data9_6 0 1246))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2276 1599 (by decide +kernel)) (Block.ok.part holds9_6 0 1246 (by decide +kernel)))

theorem holds8_7 : Block.ok 16 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_4 3352 524) (Block.part data9_5 0 2276))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 3352 524 (by decide +kernel)) (Block.ok.part holds9_5 0 2276 (by decide +kernel)))
