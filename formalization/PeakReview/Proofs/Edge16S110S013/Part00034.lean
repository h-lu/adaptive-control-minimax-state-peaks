module

public import PeakReview.Proofs.Edge16S110S013.Part00027

/-! Terminal root 16. The kernel checks every transition on 166,514 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S013
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_22 1661 2339) (Block.part data6_23 0 2896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 1661 2339 (by decide +kernel)) (Block.ok.part holds6_23 0 2896 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_21 309 3692) (Block.part data6_22 0 1661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 309 3692 (by decide +kernel)) (Block.ok.part holds6_22 0 1661 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_19 3099 901) (Block.add data6_20 (Block.part data6_21 0 309)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 3099 901 (by decide +kernel)) (Block.ok.add holds6_20 (Block.ok.part holds6_21 0 309 (by decide +kernel))))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_18 1947 2053) (Block.part data6_19 0 3099))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 1947 2053 (by decide +kernel)) (Block.ok.part holds6_19 0 3099 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_17 691 3309) (Block.part data6_18 0 1947))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 691 3309 (by decide +kernel)) (Block.ok.part holds6_18 0 1947 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_15 3398 602) (Block.add data6_16 (Block.part data6_17 0 691)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 3398 602 (by decide +kernel)) (Block.ok.add holds6_16 (Block.ok.part holds6_17 0 691 (by decide +kernel))))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_14 2111 1889) (Block.part data6_15 0 3398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 2111 1889 (by decide +kernel)) (Block.ok.part holds6_15 0 3398 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_13 585 3415) (Block.part data6_14 0 2111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 585 3415 (by decide +kernel)) (Block.ok.part holds6_14 0 2111 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_11 3260 740) (Block.add data6_12 (Block.part data6_13 0 585)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 3260 740 (by decide +kernel)) (Block.ok.add holds6_12 (Block.ok.part holds6_13 0 585 (by decide +kernel))))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_10 1851 2150) (Block.part data6_11 0 3260))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1851 2150 (by decide +kernel)) (Block.ok.part holds6_11 0 3260 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_9 570 3430) (Block.part data6_10 0 1851))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 570 3430 (by decide +kernel)) (Block.ok.part holds6_10 0 1851 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_7 3331 669) (Block.add data6_8 (Block.part data6_9 0 570)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 3331 669 (by decide +kernel)) (Block.ok.add holds6_8 (Block.ok.part holds6_9 0 570 (by decide +kernel))))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_6 2103 1897) (Block.part data6_7 0 3331))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 2103 1897 (by decide +kernel)) (Block.ok.part holds6_7 0 3331 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_5 921 3079) (Block.part data6_6 0 2103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 921 3079 (by decide +kernel)) (Block.ok.part holds6_6 0 2103 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 3679 321) (Block.add data6_4 (Block.part data6_5 0 921)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 3679 321 (by decide +kernel)) (Block.ok.add holds6_4 (Block.ok.part holds6_5 0 921 (by decide +kernel))))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 2463 1537) (Block.part data6_3 0 3679))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 2463 1537 (by decide +kernel)) (Block.ok.part holds6_3 0 3679 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1234 2766) (Block.part data6_2 0 2463))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1234 2766 (by decide +kernel)) (Block.ok.part holds6_2 0 2463 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1234))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1234 (by decide +kernel)))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_23 3147 852) data5_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 3147 852 (by decide +kernel)) holds5_24)

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_22 2348 1651) (Block.part data5_23 0 3147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 2348 1651 (by decide +kernel)) (Block.ok.part holds5_23 0 3147 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_21 1613 2385) (Block.part data5_22 0 2348))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 1613 2385 (by decide +kernel)) (Block.ok.part holds5_22 0 2348 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_20 531 3468) (Block.part data5_21 0 1613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 531 3468 (by decide +kernel)) (Block.ok.part holds5_21 0 1613 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_18 3275 724) (Block.add data5_19 (Block.part data5_20 0 531)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 3275 724 (by decide +kernel)) (Block.ok.add holds5_19 (Block.ok.part holds5_20 0 531 (by decide +kernel))))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_17 2084 1914) (Block.part data5_18 0 3275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 2084 1914 (by decide +kernel)) (Block.ok.part holds5_18 0 3275 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_16 1002 2997) (Block.part data5_17 0 2084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 1002 2997 (by decide +kernel)) (Block.ok.part holds5_17 0 2084 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_15 60 3939) (Block.part data5_16 0 1002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 60 3939 (by decide +kernel)) (Block.ok.part holds5_16 0 1002 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 3098 901) (Block.add data5_14 (Block.part data5_15 0 60)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 3098 901 (by decide +kernel)) (Block.ok.add holds5_14 (Block.ok.part holds5_15 0 60 (by decide +kernel))))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 1997 2002) (Block.part data5_13 0 3098))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 1997 2002 (by decide +kernel)) (Block.ok.part holds5_13 0 3098 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 907 3092) (Block.part data5_12 0 1997))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 907 3092 (by decide +kernel)) (Block.ok.part holds5_12 0 1997 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 3978 21) (Block.add data5_10 (Block.part data5_11 0 907)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3978 21 (by decide +kernel)) (Block.ok.add holds5_10 (Block.ok.part holds5_11 0 907 (by decide +kernel))))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 3384 615) (Block.part data5_9 0 3978))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 3384 615 (by decide +kernel)) (Block.ok.part holds5_9 0 3978 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 2238 1760) (Block.part data5_8 0 3384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 2238 1760 (by decide +kernel)) (Block.ok.part holds5_8 0 3384 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 1159 2840) (Block.part data5_7 0 2238))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1159 2840 (by decide +kernel)) (Block.ok.part holds5_7 0 2238 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_5 382 3617) (Block.part data5_6 0 1159))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 382 3617 (by decide +kernel)) (Block.ok.part holds5_6 0 1159 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 3465 533) (Block.add data5_4 (Block.part data5_5 0 382)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3465 533 (by decide +kernel)) (Block.ok.add holds5_4 (Block.ok.part holds5_5 0 382 (by decide +kernel))))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 2344 1655) (Block.part data5_3 0 3465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2344 1655 (by decide +kernel)) (Block.ok.part holds5_3 0 3465 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1133 2866) (Block.part data5_2 0 2344))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1133 2866 (by decide +kernel)) (Block.ok.part holds5_2 0 2344 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1133 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_18 3113 817) data4_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 3113 817 (by decide +kernel)) holds4_19)

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_17 2386 1544) (Block.part data4_18 0 3113))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 2386 1544 (by decide +kernel)) (Block.ok.part holds4_18 0 3113 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_16 1590 2340) (Block.part data4_17 0 2386))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 1590 2340 (by decide +kernel)) (Block.ok.part holds4_17 0 2386 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_15 730 3200) (Block.part data4_16 0 1590))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 730 3200 (by decide +kernel)) (Block.ok.part holds4_16 0 1590 (by decide +kernel)))
