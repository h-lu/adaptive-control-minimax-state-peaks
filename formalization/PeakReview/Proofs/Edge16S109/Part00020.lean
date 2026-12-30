module

public import PeakReview.Proofs.Edge16S109.Part00013

/-! Terminal root 16. The kernel checks every transition on 168,566 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S109
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_6 2658 1223) (Block.part data21_7 0 1520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 2658 1223 (by decide +kernel)) (Block.ok.part holds21_7 0 1520 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_5 3867 14) (Block.part data21_6 0 2658))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 3867 14 (by decide +kernel)) (Block.ok.part holds21_6 0 2658 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.part data21_5 1291 2576)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_5 1291 2576 (by decide +kernel))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 2439 1442) (Block.part data21_5 0 1291))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2439 1442 (by decide +kernel)) (Block.ok.part holds21_5 0 1291 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 3339 542) (Block.part data21_4 0 2439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3339 542 (by decide +kernel)) (Block.ok.part holds21_4 0 2439 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_3 465 2874)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 465 2874 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1432 2449) (Block.part data21_3 0 465))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1432 2449 (by decide +kernel)) (Block.ok.part holds21_3 0 465 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2398 1483) (Block.part data21_2 0 1432))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2398 1483 (by decide +kernel)) (Block.ok.part holds21_2 0 1432 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3193 688) (Block.part data21_1 0 2398))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3193 688 (by decide +kernel)) (Block.ok.part holds21_1 0 2398 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3193)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3193 (by decide +kernel))

theorem holds19_26 : Block.ok 16 data19_26 :=
  Block.pass (b := (Block.part data20_23 770 3253)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_23 770 3253 (by decide +kernel))

theorem holds19_25 : Block.ok 16 data19_25 :=
  Block.pass (b := (Block.add (Block.part data20_22 1485 2537) (Block.part data20_23 0 770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_22 1485 2537 (by decide +kernel)) (Block.ok.part holds20_23 0 770 (by decide +kernel)))

theorem holds19_24 : Block.ok 16 data19_24 :=
  Block.pass (b := (Block.add (Block.part data20_21 2154 1869) (Block.part data20_22 0 1485))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_21 2154 1869 (by decide +kernel)) (Block.ok.part holds20_22 0 1485 (by decide +kernel)))

theorem holds19_23 : Block.ok 16 data19_23 :=
  Block.pass (b := (Block.add (Block.part data20_20 2808 1214) (Block.part data20_21 0 2154))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_20 2808 1214 (by decide +kernel)) (Block.ok.part holds20_21 0 2154 (by decide +kernel)))

theorem holds19_22 : Block.ok 16 data19_22 :=
  Block.pass (b := (Block.add (Block.part data20_19 3324 699) (Block.part data20_20 0 2808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_19 3324 699 (by decide +kernel)) (Block.ok.part holds20_20 0 2808 (by decide +kernel)))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.add (Block.part data20_18 3794 228) (Block.part data20_19 0 3324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_18 3794 228 (by decide +kernel)) (Block.ok.part holds20_19 0 3324 (by decide +kernel)))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.part data20_18 193 3601)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_18 193 3601 (by decide +kernel))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_17 711 3312) (Block.part data20_18 0 193))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_17 711 3312 (by decide +kernel)) (Block.ok.part holds20_18 0 193 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_16 1142 2880) (Block.part data20_17 0 711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 1142 2880 (by decide +kernel)) (Block.ok.part holds20_17 0 711 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_15 1474 2549) (Block.part data20_16 0 1142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 1474 2549 (by decide +kernel)) (Block.ok.part holds20_16 0 1142 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_14 1781 2241) (Block.part data20_15 0 1474))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1781 2241 (by decide +kernel)) (Block.ok.part holds20_15 0 1474 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 2044 1979) (Block.part data20_14 0 1781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 2044 1979 (by decide +kernel)) (Block.ok.part holds20_14 0 1781 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 2209 1813) (Block.part data20_13 0 2044))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2209 1813 (by decide +kernel)) (Block.ok.part holds20_13 0 2044 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 2250 1772) (Block.part data20_12 0 2209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2250 1772 (by decide +kernel)) (Block.ok.part holds20_12 0 2209 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 2271 1752) (Block.part data20_11 0 2250))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 2271 1752 (by decide +kernel)) (Block.ok.part holds20_11 0 2250 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 2426 1596) (Block.part data20_10 0 2271))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 2426 1596 (by decide +kernel)) (Block.ok.part holds20_10 0 2271 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 2739 1284) (Block.part data20_9 0 2426))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 2739 1284 (by decide +kernel)) (Block.ok.part holds20_9 0 2426 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 2937 1085) (Block.part data20_8 0 2739))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 2937 1085 (by decide +kernel)) (Block.ok.part holds20_8 0 2739 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 3212 811) (Block.part data20_7 0 2937))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 3212 811 (by decide +kernel)) (Block.ok.part holds20_7 0 2937 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 3574 448) (Block.part data20_6 0 3212))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 3574 448 (by decide +kernel)) (Block.ok.part holds20_6 0 3212 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 3944 79) (Block.part data20_5 0 3574))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3944 79 (by decide +kernel)) (Block.ok.part holds20_5 0 3574 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.part data20_4 478 3466)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_4 478 3466 (by decide +kernel))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 1045 2977) (Block.part data20_4 0 478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 1045 2977 (by decide +kernel)) (Block.ok.part holds20_4 0 478 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 1616 2407) (Block.part data20_3 0 1045))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 1616 2407 (by decide +kernel)) (Block.ok.part holds20_3 0 1045 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 2208 1814) (Block.part data20_2 0 1616))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 2208 1814 (by decide +kernel)) (Block.ok.part holds20_2 0 1616 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 2935 1087) (Block.part data20_1 0 2208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 2935 1087 (by decide +kernel)) (Block.ok.part holds20_1 0 2208 (by decide +kernel)))

theorem holds19_0 : Block.ok 16 data19_0 :=
  Block.pass (b := (Block.part data20_0 0 2935)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_0 0 2935 (by decide +kernel))

theorem holds18_24 : Block.ok 16 data18_24 :=
  Block.pass (b := (Block.add (Block.part data19_25 3680 330) data19_26)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_25 3680 330 (by decide +kernel)) holds19_26)

theorem holds18_23 : Block.ok 16 data18_23 :=
  Block.pass (b := (Block.add (Block.part data19_24 3299 711) (Block.part data19_25 0 3680))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_24 3299 711 (by decide +kernel)) (Block.ok.part holds19_25 0 3680 (by decide +kernel)))

theorem holds18_22 : Block.ok 16 data18_22 :=
  Block.pass (b := (Block.add (Block.part data19_23 2981 1028) (Block.part data19_24 0 3299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_23 2981 1028 (by decide +kernel)) (Block.ok.part holds19_24 0 3299 (by decide +kernel)))

theorem holds18_21 : Block.ok 16 data18_21 :=
  Block.pass (b := (Block.add (Block.part data19_22 2703 1307) (Block.part data19_23 0 2981))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_22 2703 1307 (by decide +kernel)) (Block.ok.part holds19_23 0 2981 (by decide +kernel)))

theorem holds18_20 : Block.ok 16 data18_20 :=
  Block.pass (b := (Block.add (Block.part data19_21 2409 1601) (Block.part data19_22 0 2703))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds19_21 2409 1601 (by decide +kernel)) (Block.ok.part holds19_22 0 2703 (by decide +kernel)))
