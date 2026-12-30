module

public import PeakReview.Proofs.Edge16S107S006.Part00013

/-! Terminal root 16. The kernel checks every transition on 166,243 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 2431 1460) (Block.part data7_4 0 2054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 2431 1460 (by decide +kernel)) (Block.ok.part holds7_4 0 2054 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 2667 1224) (Block.part data7_3 0 2431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2667 1224 (by decide +kernel)) (Block.ok.part holds7_3 0 2431 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 3044 847) (Block.part data7_2 0 2667))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 3044 847 (by decide +kernel)) (Block.ok.part holds7_2 0 2667 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3482 409) (Block.part data7_1 0 3044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3482 409 (by decide +kernel)) (Block.ok.part holds7_1 0 3044 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3482)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3482 (by decide +kernel))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_25 3661 291) data6_26)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_25 3661 291 (by decide +kernel)) holds6_26)

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_24 3332 620) (Block.part data6_25 0 3661))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 3332 620 (by decide +kernel)) (Block.ok.part holds6_25 0 3661 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_23 2993 959) (Block.part data6_24 0 3332))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 2993 959 (by decide +kernel)) (Block.ok.part holds6_24 0 3332 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_22 2545 1406) (Block.part data6_23 0 2993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 2545 1406 (by decide +kernel)) (Block.ok.part holds6_23 0 2993 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_21 1916 2036) (Block.part data6_22 0 2545))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 1916 2036 (by decide +kernel)) (Block.ok.part holds6_22 0 2545 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_20 1280 2672) (Block.part data6_21 0 1916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 1280 2672 (by decide +kernel)) (Block.ok.part holds6_21 0 1916 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_19 790 3162) (Block.part data6_20 0 1280))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 790 3162 (by decide +kernel)) (Block.ok.part holds6_20 0 1280 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_18 319 3632) (Block.part data6_19 0 790))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 319 3632 (by decide +kernel)) (Block.ok.part holds6_19 0 790 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_16 3693 259) (Block.add data6_17 (Block.part data6_18 0 319)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 3693 259 (by decide +kernel)) (Block.ok.add holds6_17 (Block.ok.part holds6_18 0 319 (by decide +kernel))))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_15 3219 733) (Block.part data6_16 0 3693))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 3219 733 (by decide +kernel)) (Block.ok.part holds6_16 0 3693 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_14 2838 1114) (Block.part data6_15 0 3219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 2838 1114 (by decide +kernel)) (Block.ok.part holds6_15 0 3219 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_13 2419 1532) (Block.part data6_14 0 2838))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 2419 1532 (by decide +kernel)) (Block.ok.part holds6_14 0 2838 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_12 1924 2028) (Block.part data6_13 0 2419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 1924 2028 (by decide +kernel)) (Block.ok.part holds6_13 0 2419 (by decide +kernel)))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_11 1610 2342) (Block.part data6_12 0 1924))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 1610 2342 (by decide +kernel)) (Block.ok.part holds6_12 0 1924 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_10 1208 2744) (Block.part data6_11 0 1610))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1208 2744 (by decide +kernel)) (Block.ok.part holds6_11 0 1610 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_9 893 3058) (Block.part data6_10 0 1208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 893 3058 (by decide +kernel)) (Block.ok.part holds6_10 0 1208 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_8 575 3377) (Block.part data6_9 0 893))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_8 575 3377 (by decide +kernel)) (Block.ok.part holds6_9 0 893 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 305 3647) (Block.part data6_8 0 575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 305 3647 (by decide +kernel)) (Block.ok.part holds6_8 0 575 (by decide +kernel)))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 10 3942) (Block.part data6_7 0 305))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 10 3942 (by decide +kernel)) (Block.ok.part holds6_7 0 305 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 103 3849) (Block.part data6_6 0 10))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 103 3849 (by decide +kernel)) (Block.ok.part holds6_6 0 10 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 123 3828) (Block.part data6_5 0 103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 123 3828 (by decide +kernel)) (Block.ok.part holds6_5 0 103 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 146 3806) (Block.part data6_4 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 146 3806 (by decide +kernel)) (Block.ok.part holds6_4 0 123 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 7 3945) (Block.part data6_3 0 146))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 7 3945 (by decide +kernel)) (Block.ok.part holds6_3 0 146 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_0 3910 41) (Block.add data6_1 (Block.part data6_2 0 7)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_0 3910 41 (by decide +kernel)) (Block.ok.add holds6_1 (Block.ok.part holds6_2 0 7 (by decide +kernel))))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.part data6_0 0 3910)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds6_0 0 3910 (by decide +kernel))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_23 2916 1027) data5_24)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 2916 1027 (by decide +kernel)) holds5_24)

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_22 1991 1952) (Block.part data5_23 0 2916))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 1991 1952 (by decide +kernel)) (Block.ok.part holds5_23 0 2916 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_21 1030 2914) (Block.part data5_22 0 1991))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 1030 2914 (by decide +kernel)) (Block.ok.part holds5_22 0 1991 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_19 3844 99) (Block.add data5_20 (Block.part data5_21 0 1030)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 3844 99 (by decide +kernel)) (Block.ok.add holds5_20 (Block.ok.part holds5_21 0 1030 (by decide +kernel))))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_18 2690 1253) (Block.part data5_19 0 3844))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 2690 1253 (by decide +kernel)) (Block.ok.part holds5_19 0 3844 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_17 1564 2380) (Block.part data5_18 0 2690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 1564 2380 (by decide +kernel)) (Block.ok.part holds5_18 0 2690 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_16 453 3490) (Block.part data5_17 0 1564))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 453 3490 (by decide +kernel)) (Block.ok.part holds5_17 0 1564 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 3329 615) (Block.add data5_15 (Block.part data5_16 0 453)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 3329 615 (by decide +kernel)) (Block.ok.add holds5_15 (Block.ok.part holds5_16 0 453 (by decide +kernel))))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 2293 1650) (Block.part data5_14 0 3329))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 2293 1650 (by decide +kernel)) (Block.ok.part holds5_14 0 3329 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 1289 2654) (Block.part data5_13 0 2293))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 1289 2654 (by decide +kernel)) (Block.ok.part holds5_13 0 2293 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 376 3567) (Block.part data5_12 0 1289))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 376 3567 (by decide +kernel)) (Block.ok.part holds5_12 0 1289 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 3307 636) (Block.add data5_10 (Block.part data5_11 0 376)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3307 636 (by decide +kernel)) (Block.ok.add holds5_10 (Block.ok.part holds5_11 0 376 (by decide +kernel))))
