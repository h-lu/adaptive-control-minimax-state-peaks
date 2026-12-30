module

public import PeakReview.Proofs.Edge16S108.Part00013

/-! Terminal root 16. The kernel checks every transition on 165,616 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S108
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_0 : Block.ok 16 data26_0 :=
  Block.pass (b := data27_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds27_0

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.part data26_26 44 3883)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_26 44 3883 (by decide +kernel))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part data26_25 631 3295) (Block.part data26_26 0 44))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_25 631 3295 (by decide +kernel)) (Block.ok.part holds26_26 0 44 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_24 1161 2766) (Block.part data26_25 0 631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_24 1161 2766 (by decide +kernel)) (Block.ok.part holds26_25 0 631 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_23 1560 2366) (Block.part data26_24 0 1161))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_23 1560 2366 (by decide +kernel)) (Block.ok.part holds26_24 0 1161 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_22 1519 2408) (Block.part data26_23 0 1560))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_22 1519 2408 (by decide +kernel)) (Block.ok.part holds26_23 0 1560 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_21 1239 2687) (Block.part data26_22 0 1519))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_21 1239 2687 (by decide +kernel)) (Block.ok.part holds26_22 0 1519 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_20 954 2973) (Block.part data26_21 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 954 2973 (by decide +kernel)) (Block.ok.part holds26_21 0 1239 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.add (Block.part data26_19 478 3448) (Block.part data26_20 0 954))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 478 3448 (by decide +kernel)) (Block.ok.part holds26_20 0 954 (by decide +kernel)))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_17 3827 99) (Block.add data26_18 (Block.part data26_19 0 478)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 3827 99 (by decide +kernel)) (Block.ok.add holds26_18 (Block.ok.part holds26_19 0 478 (by decide +kernel))))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_16 3305 622) (Block.part data26_17 0 3827))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 3305 622 (by decide +kernel)) (Block.ok.part holds26_17 0 3827 (by decide +kernel)))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_15 2935 991) (Block.part data26_16 0 3305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 2935 991 (by decide +kernel)) (Block.ok.part holds26_16 0 3305 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_14 2576 1351) (Block.part data26_15 0 2935))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_14 2576 1351 (by decide +kernel)) (Block.ok.part holds26_15 0 2935 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_13 2288 1638) (Block.part data26_14 0 2576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 2288 1638 (by decide +kernel)) (Block.ok.part holds26_14 0 2576 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_12 1980 1947) (Block.part data26_13 0 2288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 1980 1947 (by decide +kernel)) (Block.ok.part holds26_13 0 2288 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_11 1775 2151) (Block.part data26_12 0 1980))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 1775 2151 (by decide +kernel)) (Block.ok.part holds26_12 0 1980 (by decide +kernel)))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_10 1425 2502) (Block.part data26_11 0 1775))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 1425 2502 (by decide +kernel)) (Block.ok.part holds26_11 0 1775 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_9 991 2935) (Block.part data26_10 0 1425))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 991 2935 (by decide +kernel)) (Block.ok.part holds26_10 0 1425 (by decide +kernel)))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_8 407 3520) (Block.part data26_9 0 991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 407 3520 (by decide +kernel)) (Block.ok.part holds26_9 0 991 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_7 101 3825) (Block.part data26_8 0 407))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 101 3825 (by decide +kernel)) (Block.ok.part holds26_8 0 407 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_5 3648 278) (Block.add data26_6 (Block.part data26_7 0 101)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 3648 278 (by decide +kernel)) (Block.ok.add holds26_6 (Block.ok.part holds26_7 0 101 (by decide +kernel))))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_4 2969 958) (Block.part data26_5 0 3648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 2969 958 (by decide +kernel)) (Block.ok.part holds26_5 0 3648 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_3 2234 1692) (Block.part data26_4 0 2969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_3 2234 1692 (by decide +kernel)) (Block.ok.part holds26_4 0 2969 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 1468 2459) (Block.part data26_3 0 2234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 1468 2459 (by decide +kernel)) (Block.ok.part holds26_3 0 2234 (by decide +kernel)))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 712 3214) (Block.part data26_2 0 1468))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 712 3214 (by decide +kernel)) (Block.ok.part holds26_2 0 1468 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 712))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 712 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_23 3115 820) data25_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 3115 820 (by decide +kernel)) holds25_24)

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_22 2422 1514) (Block.part data25_23 0 3115))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 2422 1514 (by decide +kernel)) (Block.ok.part holds25_23 0 3115 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_21 2264 1671) (Block.part data25_22 0 2422))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 2264 1671 (by decide +kernel)) (Block.ok.part holds25_22 0 2422 (by decide +kernel)))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_20 2312 1624) (Block.part data25_21 0 2264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 2312 1624 (by decide +kernel)) (Block.ok.part holds25_21 0 2264 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_19 1673 2262) (Block.part data25_20 0 2312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 1673 2262 (by decide +kernel)) (Block.ok.part holds25_20 0 2312 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_18 1009 2927) (Block.part data25_19 0 1673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 1009 2927 (by decide +kernel)) (Block.ok.part holds25_19 0 1673 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_17 372 3563) (Block.part data25_18 0 1009))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 372 3563 (by decide +kernel)) (Block.ok.part holds25_18 0 1009 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_15 3683 253) (Block.add data25_16 (Block.part data25_17 0 372)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_15 3683 253 (by decide +kernel)) (Block.ok.add holds25_16 (Block.ok.part holds25_17 0 372 (by decide +kernel))))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_14 3109 826) (Block.part data25_15 0 3683))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 3109 826 (by decide +kernel)) (Block.ok.part holds25_15 0 3683 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_13 2664 1272) (Block.part data25_14 0 3109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 2664 1272 (by decide +kernel)) (Block.ok.part holds25_14 0 3109 (by decide +kernel)))

theorem holds24_11 : Block.ok 16 data24_11 :=
  Block.pass (b := (Block.add (Block.part data25_12 2183 1752) (Block.part data25_13 0 2664))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_12 2183 1752 (by decide +kernel)) (Block.ok.part holds25_13 0 2664 (by decide +kernel)))

theorem holds24_10 : Block.ok 16 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_11 1880 2056) (Block.part data25_12 0 2183))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 1880 2056 (by decide +kernel)) (Block.ok.part holds25_12 0 2183 (by decide +kernel)))

theorem holds24_9 : Block.ok 16 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_10 1521 2414) (Block.part data25_11 0 1880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 1521 2414 (by decide +kernel)) (Block.ok.part holds25_11 0 1880 (by decide +kernel)))

theorem holds24_8 : Block.ok 16 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_9 1088 2848) (Block.part data25_10 0 1521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_9 1088 2848 (by decide +kernel)) (Block.ok.part holds25_10 0 1521 (by decide +kernel)))

theorem holds24_7 : Block.ok 16 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_8 592 3343) (Block.part data25_9 0 1088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 592 3343 (by decide +kernel)) (Block.ok.part holds25_9 0 1088 (by decide +kernel)))

theorem holds24_6 : Block.ok 16 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_6 3891 45) (Block.add data25_7 (Block.part data25_8 0 592)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_6 3891 45 (by decide +kernel)) (Block.ok.add holds25_7 (Block.ok.part holds25_8 0 592 (by decide +kernel))))
