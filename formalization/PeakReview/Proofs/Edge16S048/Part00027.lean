module

public import PeakReview.Proofs.Edge16S048.Part00020

/-! Terminal root 16. The kernel checks every transition on 164,427 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S048
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds25_25 : Block.ok 16 data25_25 :=
  Block.pass (b := (Block.add (Block.part data26_29 2558 1373) (Block.part data26_30 0 2432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_29 2558 1373 (by decide +kernel)) (Block.ok.part holds26_30 0 2432 (by decide +kernel)))

theorem holds25_24 : Block.ok 16 data25_24 :=
  Block.pass (b := (Block.add (Block.part data26_28 2617 1315) (Block.part data26_29 0 2558))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_28 2617 1315 (by decide +kernel)) (Block.ok.part holds26_29 0 2558 (by decide +kernel)))

theorem holds25_23 : Block.ok 16 data25_23 :=
  Block.pass (b := (Block.add (Block.part data26_27 2711 1220) (Block.part data26_28 0 2617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_27 2711 1220 (by decide +kernel)) (Block.ok.part holds26_28 0 2617 (by decide +kernel)))

theorem holds25_22 : Block.ok 16 data25_22 :=
  Block.pass (b := (Block.add (Block.part data26_26 2791 1140) (Block.part data26_27 0 2711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_26 2791 1140 (by decide +kernel)) (Block.ok.part holds26_27 0 2711 (by decide +kernel)))

theorem holds25_21 : Block.ok 16 data25_21 :=
  Block.pass (b := (Block.add (Block.part data26_25 2715 1216) (Block.part data26_26 0 2791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_25 2715 1216 (by decide +kernel)) (Block.ok.part holds26_26 0 2791 (by decide +kernel)))

theorem holds25_20 : Block.ok 16 data25_20 :=
  Block.pass (b := (Block.add (Block.part data26_24 2649 1282) (Block.part data26_25 0 2715))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_24 2649 1282 (by decide +kernel)) (Block.ok.part holds26_25 0 2715 (by decide +kernel)))

theorem holds25_19 : Block.ok 16 data25_19 :=
  Block.pass (b := (Block.add (Block.part data26_23 2869 1063) (Block.part data26_24 0 2649))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_23 2869 1063 (by decide +kernel)) (Block.ok.part holds26_24 0 2649 (by decide +kernel)))

theorem holds25_18 : Block.ok 16 data25_18 :=
  Block.pass (b := (Block.add (Block.part data26_22 3385 546) (Block.part data26_23 0 2869))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_22 3385 546 (by decide +kernel)) (Block.ok.part holds26_23 0 2869 (by decide +kernel)))

theorem holds25_17 : Block.ok 16 data25_17 :=
  Block.pass (b := (Block.part data26_22 11 3374)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds26_22 11 3374 (by decide +kernel))

theorem holds25_16 : Block.ok 16 data25_16 :=
  Block.pass (b := (Block.add (Block.part data26_21 318 3613) (Block.part data26_22 0 11))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_21 318 3613 (by decide +kernel)) (Block.ok.part holds26_22 0 11 (by decide +kernel)))

theorem holds25_15 : Block.ok 16 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_19 3741 190) (Block.add data26_20 (Block.part data26_21 0 318)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 3741 190 (by decide +kernel)) (Block.ok.add holds26_20 (Block.ok.part holds26_21 0 318 (by decide +kernel))))

theorem holds25_14 : Block.ok 16 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_18 3208 724) (Block.part data26_19 0 3741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_18 3208 724 (by decide +kernel)) (Block.ok.part holds26_19 0 3741 (by decide +kernel)))

theorem holds25_13 : Block.ok 16 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_17 2361 1570) (Block.part data26_18 0 3208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 2361 1570 (by decide +kernel)) (Block.ok.part holds26_18 0 3208 (by decide +kernel)))

theorem holds25_12 : Block.ok 16 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_16 1284 2647) (Block.part data26_17 0 2361))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 1284 2647 (by decide +kernel)) (Block.ok.part holds26_17 0 2361 (by decide +kernel)))

theorem holds25_11 : Block.ok 16 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_15 95 3836) (Block.part data26_16 0 1284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 95 3836 (by decide +kernel)) (Block.ok.part holds26_16 0 1284 (by decide +kernel)))

theorem holds25_10 : Block.ok 16 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_13 2615 1316) (Block.add data26_14 (Block.part data26_15 0 95)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 2615 1316 (by decide +kernel)) (Block.ok.add holds26_14 (Block.ok.part holds26_15 0 95 (by decide +kernel))))

theorem holds25_9 : Block.ok 16 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_12 1168 2763) (Block.part data26_13 0 2615))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 1168 2763 (by decide +kernel)) (Block.ok.part holds26_13 0 2615 (by decide +kernel)))

theorem holds25_8 : Block.ok 16 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_10 3719 212) (Block.add data26_11 (Block.part data26_12 0 1168)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_10 3719 212 (by decide +kernel)) (Block.ok.add holds26_11 (Block.ok.part holds26_12 0 1168 (by decide +kernel))))

theorem holds25_7 : Block.ok 16 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_9 2355 1577) (Block.part data26_10 0 3719))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 2355 1577 (by decide +kernel)) (Block.ok.part holds26_10 0 3719 (by decide +kernel)))

theorem holds25_6 : Block.ok 16 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_8 875 3056) (Block.part data26_9 0 2355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 875 3056 (by decide +kernel)) (Block.ok.part holds26_9 0 2355 (by decide +kernel)))

theorem holds25_5 : Block.ok 16 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_6 3284 647) (Block.add data26_7 (Block.part data26_8 0 875)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_6 3284 647 (by decide +kernel)) (Block.ok.add holds26_7 (Block.ok.part holds26_8 0 875 (by decide +kernel))))

theorem holds25_4 : Block.ok 16 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_5 1747 2184) (Block.part data26_6 0 3284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 1747 2184 (by decide +kernel)) (Block.ok.part holds26_6 0 3284 (by decide +kernel)))

theorem holds25_3 : Block.ok 16 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_4 114 3818) (Block.part data26_5 0 1747))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 114 3818 (by decide +kernel)) (Block.ok.part holds26_5 0 1747 (by decide +kernel)))

theorem holds25_2 : Block.ok 16 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 2643 1288) (Block.add data26_3 (Block.part data26_4 0 114)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 2643 1288 (by decide +kernel)) (Block.ok.add holds26_3 (Block.ok.part holds26_4 0 114 (by decide +kernel))))

theorem holds25_1 : Block.ok 16 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 1219 2712) (Block.part data26_2 0 2643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1219 2712 (by decide +kernel)) (Block.ok.part holds26_2 0 2643 (by decide +kernel)))

theorem holds25_0 : Block.ok 16 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 1219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 1219 (by decide +kernel)))

theorem holds24_27 : Block.ok 16 data24_27 :=
  Block.pass (b := (Block.add (Block.part data25_32 3015 910) data25_33)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_32 3015 910 (by decide +kernel)) holds25_33)

theorem holds24_26 : Block.ok 16 data24_26 :=
  Block.pass (b := (Block.add (Block.part data25_31 2483 1442) (Block.part data25_32 0 3015))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_31 2483 1442 (by decide +kernel)) (Block.ok.part holds25_32 0 3015 (by decide +kernel)))

theorem holds24_25 : Block.ok 16 data24_25 :=
  Block.pass (b := (Block.add (Block.part data25_30 2190 1735) (Block.part data25_31 0 2483))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_30 2190 1735 (by decide +kernel)) (Block.ok.part holds25_31 0 2483 (by decide +kernel)))

theorem holds24_24 : Block.ok 16 data24_24 :=
  Block.pass (b := (Block.add (Block.part data25_29 2006 1919) (Block.part data25_30 0 2190))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_29 2006 1919 (by decide +kernel)) (Block.ok.part holds25_30 0 2190 (by decide +kernel)))

theorem holds24_23 : Block.ok 16 data24_23 :=
  Block.pass (b := (Block.add (Block.part data25_28 1716 2209) (Block.part data25_29 0 2006))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_28 1716 2209 (by decide +kernel)) (Block.ok.part holds25_29 0 2006 (by decide +kernel)))

theorem holds24_22 : Block.ok 16 data24_22 :=
  Block.pass (b := (Block.add (Block.part data25_27 1421 2504) (Block.part data25_28 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_27 1421 2504 (by decide +kernel)) (Block.ok.part holds25_28 0 1716 (by decide +kernel)))

theorem holds24_21 : Block.ok 16 data24_21 :=
  Block.pass (b := (Block.add (Block.part data25_26 826 3099) (Block.part data25_27 0 1421))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_26 826 3099 (by decide +kernel)) (Block.ok.part holds25_27 0 1421 (by decide +kernel)))

theorem holds24_20 : Block.ok 16 data24_20 :=
  Block.pass (b := (Block.add (Block.part data25_25 313 3612) (Block.part data25_26 0 826))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_25 313 3612 (by decide +kernel)) (Block.ok.part holds25_26 0 826 (by decide +kernel)))

theorem holds24_19 : Block.ok 16 data24_19 :=
  Block.pass (b := (Block.add (Block.part data25_23 3617 308) (Block.add data25_24 (Block.part data25_25 0 313)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_23 3617 308 (by decide +kernel)) (Block.ok.add holds25_24 (Block.ok.part holds25_25 0 313 (by decide +kernel))))

theorem holds24_18 : Block.ok 16 data24_18 :=
  Block.pass (b := (Block.add (Block.part data25_22 3155 770) (Block.part data25_23 0 3617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_22 3155 770 (by decide +kernel)) (Block.ok.part holds25_23 0 3617 (by decide +kernel)))

theorem holds24_17 : Block.ok 16 data24_17 :=
  Block.pass (b := (Block.add (Block.part data25_21 2938 987) (Block.part data25_22 0 3155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_21 2938 987 (by decide +kernel)) (Block.ok.part holds25_22 0 3155 (by decide +kernel)))

theorem holds24_16 : Block.ok 16 data24_16 :=
  Block.pass (b := (Block.add (Block.part data25_20 2635 1290) (Block.part data25_21 0 2938))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_20 2635 1290 (by decide +kernel)) (Block.ok.part holds25_21 0 2938 (by decide +kernel)))

theorem holds24_15 : Block.ok 16 data24_15 :=
  Block.pass (b := (Block.add (Block.part data25_19 2079 1846) (Block.part data25_20 0 2635))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_19 2079 1846 (by decide +kernel)) (Block.ok.part holds25_20 0 2635 (by decide +kernel)))

theorem holds24_14 : Block.ok 16 data24_14 :=
  Block.pass (b := (Block.add (Block.part data25_18 1487 2438) (Block.part data25_19 0 2079))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_18 1487 2438 (by decide +kernel)) (Block.ok.part holds25_19 0 2079 (by decide +kernel)))

theorem holds24_13 : Block.ok 16 data24_13 :=
  Block.pass (b := (Block.add (Block.part data25_17 1155 2770) (Block.part data25_18 0 1487))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_17 1155 2770 (by decide +kernel)) (Block.ok.part holds25_18 0 1487 (by decide +kernel)))

theorem holds24_12 : Block.ok 16 data24_12 :=
  Block.pass (b := (Block.add (Block.part data25_16 1025 2900) (Block.part data25_17 0 1155))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_16 1025 2900 (by decide +kernel)) (Block.ok.part holds25_17 0 1155 (by decide +kernel)))
