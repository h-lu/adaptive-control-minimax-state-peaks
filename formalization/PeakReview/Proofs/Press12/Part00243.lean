module

public import PeakReview.Proofs.Press12.Part00236

/-! Terminal root 12. The kernel checks every transition on 164,773 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press12
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds26_6 : Block.ok 12 data26_6 :=
  Block.pass (b := (Block.add (Block.part data27_8 2646 1327) (Block.add data27_9 (Block.part data27_10 0 330)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_8 2646 1327 (by decide +kernel)) (Block.ok.add holds27_9 (Block.ok.part holds27_10 0 330 (by decide +kernel))))

theorem holds26_5 : Block.ok 12 data26_5 :=
  Block.pass (b := (Block.add (Block.part data27_7 987 2986) (Block.part data27_8 0 2646))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_7 987 2986 (by decide +kernel)) (Block.ok.part holds27_8 0 2646 (by decide +kernel)))

theorem holds26_4 : Block.ok 12 data26_4 :=
  Block.pass (b := (Block.add (Block.part data27_5 3305 668) (Block.add data27_6 (Block.part data27_7 0 987)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_5 3305 668 (by decide +kernel)) (Block.ok.add holds27_6 (Block.ok.part holds27_7 0 987 (by decide +kernel))))

theorem holds26_3 : Block.ok 12 data26_3 :=
  Block.pass (b := (Block.add (Block.part data27_4 1656 2317) (Block.part data27_5 0 3305))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_4 1656 2317 (by decide +kernel)) (Block.ok.part holds27_5 0 3305 (by decide +kernel)))

theorem holds26_2 : Block.ok 12 data26_2 :=
  Block.pass (b := (Block.add (Block.part data27_2 3749 224) (Block.add data27_3 (Block.part data27_4 0 1656)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_2 3749 224 (by decide +kernel)) (Block.ok.add holds27_3 (Block.ok.part holds27_4 0 1656 (by decide +kernel))))

theorem holds26_1 : Block.ok 12 data26_1 :=
  Block.pass (b := (Block.add (Block.part data27_1 1888 2085) (Block.part data27_2 0 3749))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_1 1888 2085 (by decide +kernel)) (Block.ok.part holds27_2 0 3749 (by decide +kernel)))

theorem holds26_0 : Block.ok 12 data26_0 :=
  Block.pass (b := (Block.add data27_0 (Block.part data27_1 0 1888))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds27_0 (Block.ok.part holds27_1 0 1888 (by decide +kernel)))

theorem holds25_15 : Block.ok 12 data25_15 :=
  Block.pass (b := (Block.add (Block.part data26_20 2713 1284) data26_21)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_20 2713 1284 (by decide +kernel)) holds26_21)

theorem holds25_14 : Block.ok 12 data25_14 :=
  Block.pass (b := (Block.add (Block.part data26_19 1317 2680) (Block.part data26_20 0 2713))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_19 1317 2680 (by decide +kernel)) (Block.ok.part holds26_20 0 2713 (by decide +kernel)))

theorem holds25_13 : Block.ok 12 data25_13 :=
  Block.pass (b := (Block.add (Block.part data26_17 3996 1) (Block.add data26_18 (Block.part data26_19 0 1317)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_17 3996 1 (by decide +kernel)) (Block.ok.add holds26_18 (Block.ok.part holds26_19 0 1317 (by decide +kernel))))

theorem holds25_12 : Block.ok 12 data25_12 :=
  Block.pass (b := (Block.add (Block.part data26_16 2497 1500) (Block.part data26_17 0 3996))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_16 2497 1500 (by decide +kernel)) (Block.ok.part holds26_17 0 3996 (by decide +kernel)))

theorem holds25_11 : Block.ok 12 data25_11 :=
  Block.pass (b := (Block.add (Block.part data26_15 972 3024) (Block.part data26_16 0 2497))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_15 972 3024 (by decide +kernel)) (Block.ok.part holds26_16 0 2497 (by decide +kernel)))

theorem holds25_10 : Block.ok 12 data25_10 :=
  Block.pass (b := (Block.add (Block.part data26_13 3472 525) (Block.add data26_14 (Block.part data26_15 0 972)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_13 3472 525 (by decide +kernel)) (Block.ok.add holds26_14 (Block.ok.part holds26_15 0 972 (by decide +kernel))))

theorem holds25_9 : Block.ok 12 data25_9 :=
  Block.pass (b := (Block.add (Block.part data26_12 2001 1995) (Block.part data26_13 0 3472))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_12 2001 1995 (by decide +kernel)) (Block.ok.part holds26_13 0 3472 (by decide +kernel)))

theorem holds25_8 : Block.ok 12 data25_8 :=
  Block.pass (b := (Block.add (Block.part data26_11 549 3448) (Block.part data26_12 0 2001))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_11 549 3448 (by decide +kernel)) (Block.ok.part holds26_12 0 2001 (by decide +kernel)))

theorem holds25_7 : Block.ok 12 data25_7 :=
  Block.pass (b := (Block.add (Block.part data26_9 3101 895) (Block.add data26_10 (Block.part data26_11 0 549)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_9 3101 895 (by decide +kernel)) (Block.ok.add holds26_10 (Block.ok.part holds26_11 0 549 (by decide +kernel))))

theorem holds25_6 : Block.ok 12 data25_6 :=
  Block.pass (b := (Block.add (Block.part data26_8 1628 2369) (Block.part data26_9 0 3101))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_8 1628 2369 (by decide +kernel)) (Block.ok.part holds26_9 0 3101 (by decide +kernel)))

theorem holds25_5 : Block.ok 12 data25_5 :=
  Block.pass (b := (Block.add (Block.part data26_7 80 3917) (Block.part data26_8 0 1628))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_7 80 3917 (by decide +kernel)) (Block.ok.part holds26_8 0 1628 (by decide +kernel)))

theorem holds25_4 : Block.ok 12 data25_4 :=
  Block.pass (b := (Block.add (Block.part data26_5 2572 1425) (Block.add data26_6 (Block.part data26_7 0 80)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_5 2572 1425 (by decide +kernel)) (Block.ok.add holds26_6 (Block.ok.part holds26_7 0 80 (by decide +kernel))))

theorem holds25_3 : Block.ok 12 data25_3 :=
  Block.pass (b := (Block.add (Block.part data26_4 980 3017) (Block.part data26_5 0 2572))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_4 980 3017 (by decide +kernel)) (Block.ok.part holds26_5 0 2572 (by decide +kernel)))

theorem holds25_2 : Block.ok 12 data25_2 :=
  Block.pass (b := (Block.add (Block.part data26_2 3559 438) (Block.add data26_3 (Block.part data26_4 0 980)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_2 3559 438 (by decide +kernel)) (Block.ok.add holds26_3 (Block.ok.part holds26_4 0 980 (by decide +kernel))))

theorem holds25_1 : Block.ok 12 data25_1 :=
  Block.pass (b := (Block.add (Block.part data26_1 1891 2106) (Block.part data26_2 0 3559))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds26_1 1891 2106 (by decide +kernel)) (Block.ok.part holds26_2 0 3559 (by decide +kernel)))

theorem holds25_0 : Block.ok 12 data25_0 :=
  Block.pass (b := (Block.add data26_0 (Block.part data26_1 0 1891))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds26_0 (Block.ok.part holds26_1 0 1891 (by decide +kernel)))

theorem holds24_10 : Block.ok 12 data24_10 :=
  Block.pass (b := (Block.add (Block.part data25_14 2236 1630) data25_15)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_14 2236 1630 (by decide +kernel)) holds25_15)

theorem holds24_9 : Block.ok 12 data24_9 :=
  Block.pass (b := (Block.add (Block.part data25_13 673 3193) (Block.part data25_14 0 2236))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_13 673 3193 (by decide +kernel)) (Block.ok.part holds25_14 0 2236 (by decide +kernel)))

theorem holds24_8 : Block.ok 12 data24_8 :=
  Block.pass (b := (Block.add (Block.part data25_11 2870 996) (Block.add data25_12 (Block.part data25_13 0 673)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_11 2870 996 (by decide +kernel)) (Block.ok.add holds25_12 (Block.ok.part holds25_13 0 673 (by decide +kernel))))

theorem holds24_7 : Block.ok 12 data24_7 :=
  Block.pass (b := (Block.add (Block.part data25_10 1087 2779) (Block.part data25_11 0 2870))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_10 1087 2779 (by decide +kernel)) (Block.ok.part holds25_11 0 2870 (by decide +kernel)))

theorem holds24_6 : Block.ok 12 data24_6 :=
  Block.pass (b := (Block.add (Block.part data25_8 3425 441) (Block.add data25_9 (Block.part data25_10 0 1087)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_8 3425 441 (by decide +kernel)) (Block.ok.add holds25_9 (Block.ok.part holds25_10 0 1087 (by decide +kernel))))

theorem holds24_5 : Block.ok 12 data24_5 :=
  Block.pass (b := (Block.add (Block.part data25_7 1545 2321) (Block.part data25_8 0 3425))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_7 1545 2321 (by decide +kernel)) (Block.ok.part holds25_8 0 3425 (by decide +kernel)))

theorem holds24_4 : Block.ok 12 data24_4 :=
  Block.pass (b := (Block.add (Block.part data25_5 3638 228) (Block.add data25_6 (Block.part data25_7 0 1545)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_5 3638 228 (by decide +kernel)) (Block.ok.add holds25_6 (Block.ok.part holds25_7 0 1545 (by decide +kernel))))

theorem holds24_3 : Block.ok 12 data24_3 :=
  Block.pass (b := (Block.add (Block.part data25_4 1716 2150) (Block.part data25_5 0 3638))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_4 1716 2150 (by decide +kernel)) (Block.ok.part holds25_5 0 3638 (by decide +kernel)))

theorem holds24_2 : Block.ok 12 data24_2 :=
  Block.pass (b := (Block.add (Block.part data25_2 3798 68) (Block.add data25_3 (Block.part data25_4 0 1716)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_2 3798 68 (by decide +kernel)) (Block.ok.add holds25_3 (Block.ok.part holds25_4 0 1716 (by decide +kernel))))

theorem holds24_1 : Block.ok 12 data24_1 :=
  Block.pass (b := (Block.add (Block.part data25_1 2073 1793) (Block.part data25_2 0 3798))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds25_1 2073 1793 (by decide +kernel)) (Block.ok.part holds25_2 0 3798 (by decide +kernel)))

theorem holds24_0 : Block.ok 12 data24_0 :=
  Block.pass (b := (Block.add data25_0 (Block.part data25_1 0 2073))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds25_0 (Block.ok.part holds25_1 0 2073 (by decide +kernel)))

theorem holds23_7 : Block.ok 12 data23_7 :=
  Block.pass (b := (Block.add (Block.part data24_9 2720 1258) data24_10)) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_9 2720 1258 (by decide +kernel)) holds24_10)

theorem holds23_6 : Block.ok 12 data23_6 :=
  Block.pass (b := (Block.add (Block.part data24_8 1256 2722) (Block.part data24_9 0 2720))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_8 1256 2722 (by decide +kernel)) (Block.ok.part holds24_9 0 2720 (by decide +kernel)))

theorem holds23_5 : Block.ok 12 data23_5 :=
  Block.pass (b := (Block.add (Block.part data24_6 3731 247) (Block.add data24_7 (Block.part data24_8 0 1256)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_6 3731 247 (by decide +kernel)) (Block.ok.add holds24_7 (Block.ok.part holds24_8 0 1256 (by decide +kernel))))

theorem holds23_4 : Block.ok 12 data23_4 :=
  Block.pass (b := (Block.add (Block.part data24_5 2322 1656) (Block.part data24_6 0 3731))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_5 2322 1656 (by decide +kernel)) (Block.ok.part holds24_6 0 3731 (by decide +kernel)))

theorem holds23_3 : Block.ok 12 data23_3 :=
  Block.pass (b := (Block.add (Block.part data24_4 826 3152) (Block.part data24_5 0 2322))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_4 826 3152 (by decide +kernel)) (Block.ok.part holds24_5 0 2322 (by decide +kernel)))

theorem holds23_2 : Block.ok 12 data23_2 :=
  Block.pass (b := (Block.add (Block.part data24_2 3138 840) (Block.add data24_3 (Block.part data24_4 0 826)))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_2 3138 840 (by decide +kernel)) (Block.ok.add holds24_3 (Block.ok.part holds24_4 0 826 (by decide +kernel))))

theorem holds23_1 : Block.ok 12 data23_1 :=
  Block.pass (b := (Block.add (Block.part data24_1 1759 2219) (Block.part data24_2 0 3138))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds24_1 1759 2219 (by decide +kernel)) (Block.ok.part holds24_2 0 3138 (by decide +kernel)))

theorem holds23_0 : Block.ok 12 data23_0 :=
  Block.pass (b := (Block.add data24_0 (Block.part data24_1 0 1759))) (pressureRule 12 domain) domain
    (by decide +kernel)
    (Block.ok.add holds24_0 (Block.ok.part holds24_1 0 1759 (by decide +kernel)))
