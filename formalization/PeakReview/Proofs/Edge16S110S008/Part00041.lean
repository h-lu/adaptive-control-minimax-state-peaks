module

public import PeakReview.Proofs.Edge16S110S008.Part00034

/-! Terminal root 16. The kernel checks every transition on 168,177 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 697 (by decide +kernel)))

theorem holds4_23 : Block.ok 16 data4_23 :=
  Block.pass (b := (Block.add (Block.part data5_29 2729 1215) data5_30)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_29 2729 1215 (by decide +kernel)) holds5_30)

theorem holds4_22 : Block.ok 16 data4_22 :=
  Block.pass (b := (Block.add (Block.part data5_28 1556 2389) (Block.part data5_29 0 2729))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_28 1556 2389 (by decide +kernel)) (Block.ok.part holds5_29 0 2729 (by decide +kernel)))

theorem holds4_21 : Block.ok 16 data4_21 :=
  Block.pass (b := (Block.add (Block.part data5_27 472 3472) (Block.part data5_28 0 1556))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_27 472 3472 (by decide +kernel)) (Block.ok.part holds5_28 0 1556 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_25 3284 660) (Block.add data5_26 (Block.part data5_27 0 472)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_25 3284 660 (by decide +kernel)) (Block.ok.add holds5_26 (Block.ok.part holds5_27 0 472 (by decide +kernel))))

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_24 2073 1872) (Block.part data5_25 0 3284))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_24 2073 1872 (by decide +kernel)) (Block.ok.part holds5_25 0 3284 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_23 872 3072) (Block.part data5_24 0 2073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 872 3072 (by decide +kernel)) (Block.ok.part holds5_24 0 2073 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_21 3634 310) (Block.add data5_22 (Block.part data5_23 0 872)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 3634 310 (by decide +kernel)) (Block.ok.add holds5_22 (Block.ok.part holds5_23 0 872 (by decide +kernel))))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_20 2397 1548) (Block.part data5_21 0 3634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_20 2397 1548 (by decide +kernel)) (Block.ok.part holds5_21 0 3634 (by decide +kernel)))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_19 1249 2695) (Block.part data5_20 0 2397))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 1249 2695 (by decide +kernel)) (Block.ok.part holds5_20 0 2397 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_18 241 3704) (Block.part data5_19 0 1249))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 241 3704 (by decide +kernel)) (Block.ok.part holds5_19 0 1249 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_16 3145 800) (Block.add data5_17 (Block.part data5_18 0 241)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 3145 800 (by decide +kernel)) (Block.ok.add holds5_17 (Block.ok.part holds5_18 0 241 (by decide +kernel))))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_15 2210 1734) (Block.part data5_16 0 3145))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_15 2210 1734 (by decide +kernel)) (Block.ok.part holds5_16 0 3145 (by decide +kernel)))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_14 1163 2782) (Block.part data5_15 0 2210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 1163 2782 (by decide +kernel)) (Block.ok.part holds5_15 0 2210 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_13 19 3925) (Block.part data5_14 0 1163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 19 3925 (by decide +kernel)) (Block.ok.part holds5_14 0 1163 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 2757 1187) (Block.add data5_12 (Block.part data5_13 0 19)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 2757 1187 (by decide +kernel)) (Block.ok.add holds5_12 (Block.ok.part holds5_13 0 19 (by decide +kernel))))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_10 1496 2449) (Block.part data5_11 0 2757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_10 1496 2449 (by decide +kernel)) (Block.ok.part holds5_11 0 2757 (by decide +kernel)))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_9 220 3724) (Block.part data5_10 0 1496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 220 3724 (by decide +kernel)) (Block.ok.part holds5_10 0 1496 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 3002 942) (Block.add data5_8 (Block.part data5_9 0 220)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 3002 942 (by decide +kernel)) (Block.ok.add holds5_8 (Block.ok.part holds5_9 0 220 (by decide +kernel))))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 1834 2111) (Block.part data5_7 0 3002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1834 2111 (by decide +kernel)) (Block.ok.part holds5_7 0 3002 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_5 636 3308) (Block.part data5_6 0 1834))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_5 636 3308 (by decide +kernel)) (Block.ok.part holds5_6 0 1834 (by decide +kernel)))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 3437 507) (Block.add data5_4 (Block.part data5_5 0 636)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 3437 507 (by decide +kernel)) (Block.ok.add holds5_4 (Block.ok.part holds5_5 0 636 (by decide +kernel))))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 2310 1635) (Block.part data5_3 0 3437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2310 1635 (by decide +kernel)) (Block.ok.part holds5_3 0 3437 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1150 2794) (Block.part data5_2 0 2310))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1150 2794 (by decide +kernel)) (Block.ok.part holds5_2 0 2310 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1150 (by decide +kernel)))

theorem holds3_19 : Block.ok 16 data3_19 :=
  Block.pass (b := (Block.add (Block.part data4_22 3266 738) data4_23)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_22 3266 738 (by decide +kernel)) holds4_23)

theorem holds3_18 : Block.ok 16 data3_18 :=
  Block.pass (b := (Block.add (Block.part data4_21 2569 1436) (Block.part data4_22 0 3266))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_21 2569 1436 (by decide +kernel)) (Block.ok.part holds4_22 0 3266 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_20 1839 2165) (Block.part data4_21 0 2569))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_20 1839 2165 (by decide +kernel)) (Block.ok.part holds4_21 0 2569 (by decide +kernel)))

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_19 1128 2877) (Block.part data4_20 0 1839))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 1128 2877 (by decide +kernel)) (Block.ok.part holds4_20 0 1839 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_18 408 3596) (Block.part data4_19 0 1128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 408 3596 (by decide +kernel)) (Block.ok.part holds4_19 0 1128 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 3616 389) (Block.add data4_17 (Block.part data4_18 0 408)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 3616 389 (by decide +kernel)) (Block.ok.add holds4_17 (Block.ok.part holds4_18 0 408 (by decide +kernel))))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 2691 1313) (Block.part data4_16 0 3616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 2691 1313 (by decide +kernel)) (Block.ok.part holds4_16 0 3616 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 1861 2144) (Block.part data4_15 0 2691))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 1861 2144 (by decide +kernel)) (Block.ok.part holds4_15 0 2691 (by decide +kernel)))

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_13 1134 2870) (Block.part data4_14 0 1861))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_13 1134 2870 (by decide +kernel)) (Block.ok.part holds4_14 0 1861 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_12 335 3669) (Block.part data4_13 0 1134))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 335 3669 (by decide +kernel)) (Block.ok.part holds4_13 0 1134 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_10 3405 599) (Block.add data4_11 (Block.part data4_12 0 335)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_10 3405 599 (by decide +kernel)) (Block.ok.add holds4_11 (Block.ok.part holds4_12 0 335 (by decide +kernel))))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_9 2495 1510) (Block.part data4_10 0 3405))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 2495 1510 (by decide +kernel)) (Block.ok.part holds4_10 0 3405 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_8 1710 2294) (Block.part data4_9 0 2495))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 1710 2294 (by decide +kernel)) (Block.ok.part holds4_9 0 2495 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_7 976 3029) (Block.part data4_8 0 1710))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 976 3029 (by decide +kernel)) (Block.ok.part holds4_8 0 1710 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_6 173 3831) (Block.part data4_7 0 976))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 173 3831 (by decide +kernel)) (Block.ok.part holds4_7 0 976 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 3298 707) (Block.add data4_5 (Block.part data4_6 0 173)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 3298 707 (by decide +kernel)) (Block.ok.add holds4_5 (Block.ok.part holds4_6 0 173 (by decide +kernel))))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 2431 1573) (Block.part data4_4 0 3298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 2431 1573 (by decide +kernel)) (Block.ok.part holds4_4 0 3298 (by decide +kernel)))
