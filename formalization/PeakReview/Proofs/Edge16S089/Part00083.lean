module

public import PeakReview.Proofs.Edge16S089.Part00076

/-! Terminal root 16. The kernel checks every transition on 167,179 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S089
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds15_21 : Block.ok 16 data15_21 :=
  Block.pass (b := (Block.add (Block.part data16_30 2044 1943) (Block.add data16_31 (Block.part data16_32 0 33)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_30 2044 1943 (by decide +kernel)) (Block.ok.add holds16_31 (Block.ok.part holds16_32 0 33 (by decide +kernel))))

theorem holds15_20 : Block.ok 16 data15_20 :=
  Block.pass (b := (Block.add (Block.part data16_29 5 3982) (Block.part data16_30 0 2044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_29 5 3982 (by decide +kernel)) (Block.ok.part holds16_30 0 2044 (by decide +kernel)))

theorem holds15_19 : Block.ok 16 data15_19 :=
  Block.pass (b := (Block.add (Block.part data16_27 1902 2085) (Block.add data16_28 (Block.part data16_29 0 5)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_27 1902 2085 (by decide +kernel)) (Block.ok.add holds16_28 (Block.ok.part holds16_29 0 5 (by decide +kernel))))

theorem holds15_18 : Block.ok 16 data15_18 :=
  Block.pass (b := (Block.add (Block.part data16_25 3934 53) (Block.add data16_26 (Block.part data16_27 0 1902)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_25 3934 53 (by decide +kernel)) (Block.ok.add holds16_26 (Block.ok.part holds16_27 0 1902 (by decide +kernel))))

theorem holds15_17 : Block.ok 16 data15_17 :=
  Block.pass (b := (Block.add (Block.part data16_24 2075 1912) (Block.part data16_25 0 3934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_24 2075 1912 (by decide +kernel)) (Block.ok.part holds16_25 0 3934 (by decide +kernel)))

theorem holds15_16 : Block.ok 16 data15_16 :=
  Block.pass (b := (Block.add (Block.part data16_23 236 3751) (Block.part data16_24 0 2075))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_23 236 3751 (by decide +kernel)) (Block.ok.part holds16_24 0 2075 (by decide +kernel)))

theorem holds15_15 : Block.ok 16 data15_15 :=
  Block.pass (b := (Block.add (Block.part data16_21 2413 1574) (Block.add data16_22 (Block.part data16_23 0 236)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_21 2413 1574 (by decide +kernel)) (Block.ok.add holds16_22 (Block.ok.part holds16_23 0 236 (by decide +kernel))))

theorem holds15_14 : Block.ok 16 data15_14 :=
  Block.pass (b := (Block.add (Block.part data16_20 656 3331) (Block.part data16_21 0 2413))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_20 656 3331 (by decide +kernel)) (Block.ok.part holds16_21 0 2413 (by decide +kernel)))

theorem holds15_13 : Block.ok 16 data15_13 :=
  Block.pass (b := (Block.add (Block.part data16_18 2790 1197) (Block.add data16_19 (Block.part data16_20 0 656)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_18 2790 1197 (by decide +kernel)) (Block.ok.add holds16_19 (Block.ok.part holds16_20 0 656 (by decide +kernel))))

theorem holds15_12 : Block.ok 16 data15_12 :=
  Block.pass (b := (Block.add (Block.part data16_17 998 2989) (Block.part data16_18 0 2790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_17 998 2989 (by decide +kernel)) (Block.ok.part holds16_18 0 2790 (by decide +kernel)))

theorem holds15_11 : Block.ok 16 data15_11 :=
  Block.pass (b := (Block.add (Block.part data16_15 3271 716) (Block.add data16_16 (Block.part data16_17 0 998)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_15 3271 716 (by decide +kernel)) (Block.ok.add holds16_16 (Block.ok.part holds16_17 0 998 (by decide +kernel))))

theorem holds15_10 : Block.ok 16 data15_10 :=
  Block.pass (b := (Block.add (Block.part data16_14 1350 2637) (Block.part data16_15 0 3271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_14 1350 2637 (by decide +kernel)) (Block.ok.part holds16_15 0 3271 (by decide +kernel)))

theorem holds15_9 : Block.ok 16 data15_9 :=
  Block.pass (b := (Block.add (Block.part data16_12 3601 386) (Block.add data16_13 (Block.part data16_14 0 1350)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_12 3601 386 (by decide +kernel)) (Block.ok.add holds16_13 (Block.ok.part holds16_14 0 1350 (by decide +kernel))))

theorem holds15_8 : Block.ok 16 data15_8 :=
  Block.pass (b := (Block.add (Block.part data16_11 1937 2050) (Block.part data16_12 0 3601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_11 1937 2050 (by decide +kernel)) (Block.ok.part holds16_12 0 3601 (by decide +kernel)))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_10 280 3707) (Block.part data16_11 0 1937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_10 280 3707 (by decide +kernel)) (Block.ok.part holds16_11 0 1937 (by decide +kernel)))

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_8 2604 1383) (Block.add data16_9 (Block.part data16_10 0 280)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_8 2604 1383 (by decide +kernel)) (Block.ok.add holds16_9 (Block.ok.part holds16_10 0 280 (by decide +kernel))))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_7 816 3171) (Block.part data16_8 0 2604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 816 3171 (by decide +kernel)) (Block.ok.part holds16_8 0 2604 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_5 3055 932) (Block.add data16_6 (Block.part data16_7 0 816)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 3055 932 (by decide +kernel)) (Block.ok.add holds16_6 (Block.ok.part holds16_7 0 816 (by decide +kernel))))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_4 1285 2702) (Block.part data16_5 0 3055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1285 2702 (by decide +kernel)) (Block.ok.part holds16_5 0 3055 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 3588 399) (Block.add data16_3 (Block.part data16_4 0 1285)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 3588 399 (by decide +kernel)) (Block.ok.add holds16_3 (Block.ok.part holds16_4 0 1285 (by decide +kernel))))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 1763 2224) (Block.part data16_2 0 3588))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 1763 2224 (by decide +kernel)) (Block.ok.part holds16_2 0 3588 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 1763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 1763 (by decide +kernel)))

theorem holds14_19 : Block.ok 16 data14_19 :=
  Block.pass (b := (Block.add (Block.part data15_26 2741 1278) data15_27)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_26 2741 1278 (by decide +kernel)) holds15_27)

theorem holds14_18 : Block.ok 16 data14_18 :=
  Block.pass (b := (Block.add (Block.part data15_25 1234 2785) (Block.part data15_26 0 2741))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_25 1234 2785 (by decide +kernel)) (Block.ok.part holds15_26 0 2741 (by decide +kernel)))

theorem holds14_17 : Block.ok 16 data14_17 :=
  Block.pass (b := (Block.add (Block.part data15_23 3788 232) (Block.add data15_24 (Block.part data15_25 0 1234)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_23 3788 232 (by decide +kernel)) (Block.ok.add holds15_24 (Block.ok.part holds15_25 0 1234 (by decide +kernel))))

theorem holds14_16 : Block.ok 16 data14_16 :=
  Block.pass (b := (Block.add (Block.part data15_22 2267 1752) (Block.part data15_23 0 3788))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_22 2267 1752 (by decide +kernel)) (Block.ok.part holds15_23 0 3788 (by decide +kernel)))

theorem holds14_15 : Block.ok 16 data14_15 :=
  Block.pass (b := (Block.add (Block.part data15_21 767 3252) (Block.part data15_22 0 2267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_21 767 3252 (by decide +kernel)) (Block.ok.part holds15_22 0 2267 (by decide +kernel)))

theorem holds14_14 : Block.ok 16 data14_14 :=
  Block.pass (b := (Block.add (Block.part data15_19 3250 770) (Block.add data15_20 (Block.part data15_21 0 767)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_19 3250 770 (by decide +kernel)) (Block.ok.add holds15_20 (Block.ok.part holds15_21 0 767 (by decide +kernel))))

theorem holds14_13 : Block.ok 16 data14_13 :=
  Block.pass (b := (Block.add (Block.part data15_18 1604 2415) (Block.part data15_19 0 3250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_18 1604 2415 (by decide +kernel)) (Block.ok.part holds15_19 0 3250 (by decide +kernel)))

theorem holds14_12 : Block.ok 16 data14_12 :=
  Block.pass (b := (Block.add (Block.part data15_17 6 4013) (Block.part data15_18 0 1604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_17 6 4013 (by decide +kernel)) (Block.ok.part holds15_18 0 1604 (by decide +kernel)))

theorem holds14_11 : Block.ok 16 data14_11 :=
  Block.pass (b := (Block.add (Block.part data15_15 2392 1628) (Block.add data15_16 (Block.part data15_17 0 6)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_15 2392 1628 (by decide +kernel)) (Block.ok.add holds15_16 (Block.ok.part holds15_17 0 6 (by decide +kernel))))

theorem holds14_10 : Block.ok 16 data14_10 :=
  Block.pass (b := (Block.add (Block.part data15_14 786 3233) (Block.part data15_15 0 2392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_14 786 3233 (by decide +kernel)) (Block.ok.part holds15_15 0 2392 (by decide +kernel)))

theorem holds14_9 : Block.ok 16 data14_9 :=
  Block.pass (b := (Block.add (Block.part data15_12 3051 968) (Block.add data15_13 (Block.part data15_14 0 786)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_12 3051 968 (by decide +kernel)) (Block.ok.add holds15_13 (Block.ok.part holds15_14 0 786 (by decide +kernel))))

theorem holds14_8 : Block.ok 16 data14_8 :=
  Block.pass (b := (Block.add (Block.part data15_11 1440 2580) (Block.part data15_12 0 3051))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_11 1440 2580 (by decide +kernel)) (Block.ok.part holds15_12 0 3051 (by decide +kernel)))

theorem holds14_7 : Block.ok 16 data14_7 :=
  Block.pass (b := (Block.add (Block.part data15_9 3797 222) (Block.add data15_10 (Block.part data15_11 0 1440)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_9 3797 222 (by decide +kernel)) (Block.ok.add holds15_10 (Block.ok.part holds15_11 0 1440 (by decide +kernel))))

theorem holds14_6 : Block.ok 16 data14_6 :=
  Block.pass (b := (Block.add (Block.part data15_8 2162 1857) (Block.part data15_9 0 3797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_8 2162 1857 (by decide +kernel)) (Block.ok.part holds15_9 0 3797 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_7 481 3539) (Block.part data15_8 0 2162))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_7 481 3539 (by decide +kernel)) (Block.ok.part holds15_8 0 2162 (by decide +kernel)))

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 2731 1288) (Block.add data15_6 (Block.part data15_7 0 481)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 2731 1288 (by decide +kernel)) (Block.ok.add holds15_6 (Block.ok.part holds15_7 0 481 (by decide +kernel))))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 1095 2924) (Block.part data15_5 0 2731))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 1095 2924 (by decide +kernel)) (Block.ok.part holds15_5 0 2731 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 3347 672) (Block.add data15_3 (Block.part data15_4 0 1095)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 3347 672 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 1095 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1646 2373) (Block.part data15_2 0 3347))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1646 2373 (by decide +kernel)) (Block.ok.part holds15_2 0 3347 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1646))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1646 (by decide +kernel)))
