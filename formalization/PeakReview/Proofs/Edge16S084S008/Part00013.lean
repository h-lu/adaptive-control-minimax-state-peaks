module

public import PeakReview.Proofs.Edge16S084S008.Part00006

/-! Terminal root 16. The kernel checks every transition on 162,720 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S084S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.part data6_9 157 3229)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_9 157 3229 (by decide +kernel))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_8 880 3079) (Block.part data6_9 0 157))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 880 3079 (by decide +kernel)) (Block.ok.part holds6_9 0 157 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_7 1574 2386) (Block.part data6_8 0 880))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 1574 2386 (by decide +kernel)) (Block.ok.part holds6_8 0 880 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_6 2333 1626) (Block.part data6_7 0 1574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2333 1626 (by decide +kernel)) (Block.ok.part holds6_7 0 1574 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_5 3228 732) (Block.part data6_6 0 2333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 3228 732 (by decide +kernel)) (Block.ok.part holds6_6 0 2333 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.part data6_5 561 2667)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_5 561 2667 (by decide +kernel))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_4 1987 1972) (Block.part data6_5 0 561))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 1987 1972 (by decide +kernel)) (Block.ok.part holds6_5 0 561 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_3 3201 759) (Block.part data6_4 0 1987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3201 759 (by decide +kernel)) (Block.ok.part holds6_4 0 1987 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.part data6_3 238 2963)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_3 238 2963 (by decide +kernel))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_2 1204 2755) (Block.part data6_3 0 238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1204 2755 (by decide +kernel)) (Block.ok.part holds6_3 0 238 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_1 2058 1902) (Block.part data6_2 0 1204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 2058 1902 (by decide +kernel)) (Block.ok.part holds6_2 0 1204 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 2899 1060) (Block.part data6_1 0 2058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 2899 1060 (by decide +kernel)) (Block.ok.part holds6_1 0 2058 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 2899)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 2899 (by decide +kernel))

theorem holds4_22 : Block.ok 16 data4_22 :=
  Block.pass (b := (Block.add (Block.part data5_23 3426 499) data5_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 3426 499 (by decide +kernel)) holds5_24)

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_22 3095 830) (Block.part data5_23 0 3426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 3095 830 (by decide +kernel)) (Block.ok.part holds5_23 0 3426 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_21 2726 1199) (Block.part data5_22 0 3095))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 2726 1199 (by decide +kernel)) (Block.ok.part holds5_22 0 3095 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_20 2313 1612) (Block.part data5_21 0 2726))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 2313 1612 (by decide +kernel)) (Block.ok.part holds5_21 0 2726 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_19 1915 2010) (Block.part data5_20 0 2313))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 1915 2010 (by decide +kernel)) (Block.ok.part holds5_20 0 2313 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_18 1500 2425) (Block.part data5_19 0 1915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 1500 2425 (by decide +kernel)) (Block.ok.part holds5_19 0 1915 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_17 1098 2827) (Block.part data5_18 0 1500))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 1098 2827 (by decide +kernel)) (Block.ok.part holds5_18 0 1500 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_16 538 3387) (Block.part data5_17 0 1098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 538 3387 (by decide +kernel)) (Block.ok.part holds5_17 0 1098 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_14 3871 54) (Block.add data5_15 (Block.part data5_16 0 538)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 3871 54 (by decide +kernel)) (Block.ok.add holds5_15 (Block.ok.part holds5_16 0 538 (by decide +kernel))))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_13 3346 579) (Block.part data5_14 0 3871))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 3346 579 (by decide +kernel)) (Block.ok.part holds5_14 0 3871 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_12 2847 1078) (Block.part data5_13 0 3346))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 2847 1078 (by decide +kernel)) (Block.ok.part holds5_13 0 3346 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_11 2439 1486) (Block.part data5_12 0 2847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 2439 1486 (by decide +kernel)) (Block.ok.part holds5_12 0 2847 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_10 2067 1858) (Block.part data5_11 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 2067 1858 (by decide +kernel)) (Block.ok.part holds5_11 0 2439 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_9 1783 2142) (Block.part data5_10 0 2067))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 1783 2142 (by decide +kernel)) (Block.ok.part holds5_10 0 2067 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_8 1521 2404) (Block.part data5_9 0 1783))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 1521 2404 (by decide +kernel)) (Block.ok.part holds5_9 0 1783 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_7 1280 2645) (Block.part data5_8 0 1521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1280 2645 (by decide +kernel)) (Block.ok.part holds5_8 0 1521 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_6 1193 2732) (Block.part data5_7 0 1280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1193 2732 (by decide +kernel)) (Block.ok.part holds5_7 0 1280 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_5 950 2975) (Block.part data5_6 0 1193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 950 2975 (by decide +kernel)) (Block.ok.part holds5_6 0 1193 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 740 3185) (Block.part data5_5 0 950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 740 3185 (by decide +kernel)) (Block.ok.part holds5_5 0 950 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 526 3399) (Block.part data5_4 0 740))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 526 3399 (by decide +kernel)) (Block.ok.part holds5_4 0 740 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 417 3508) (Block.part data5_3 0 526))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 417 3508 (by decide +kernel)) (Block.ok.part holds5_3 0 526 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 213 3712) (Block.part data5_2 0 417))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 213 3712 (by decide +kernel)) (Block.ok.part holds5_2 0 417 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 213 (by decide +kernel)))

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_21 2852 1007) data4_22)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_21 2852 1007 (by decide +kernel)) holds4_22)

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_20 1934 1925) (Block.part data4_21 0 2852))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 1934 1925 (by decide +kernel)) (Block.ok.part holds4_21 0 2852 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_19 995 2865) (Block.part data4_20 0 1934))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 995 2865 (by decide +kernel)) (Block.ok.part holds4_20 0 1934 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_18 176 3683) (Block.part data4_19 0 995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 176 3683 (by decide +kernel)) (Block.ok.part holds4_19 0 995 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 3103 757) (Block.add data4_17 (Block.part data4_18 0 176)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 3103 757 (by decide +kernel)) (Block.ok.add holds4_17 (Block.ok.part holds4_18 0 176 (by decide +kernel))))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 2165 1694) (Block.part data4_16 0 3103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 2165 1694 (by decide +kernel)) (Block.ok.part holds4_16 0 3103 (by decide +kernel)))
