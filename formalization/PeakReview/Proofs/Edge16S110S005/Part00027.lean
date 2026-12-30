module

public import PeakReview.Proofs.Edge16S110S005.Part00020

/-! Terminal root 16. The kernel checks every transition on 164,823 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_11 : Block.ok 16 data3_11 :=
  Block.pass (b := (Block.add (Block.part data4_12 464 3542) (Block.part data4_13 0 888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_12 464 3542 (by decide +kernel)) (Block.ok.part holds4_13 0 888 (by decide +kernel)))

theorem holds3_10 : Block.ok 16 data3_10 :=
  Block.pass (b := (Block.add (Block.part data4_11 118 3888) (Block.part data4_12 0 464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_11 118 3888 (by decide +kernel)) (Block.ok.part holds4_12 0 464 (by decide +kernel)))

theorem holds3_9 : Block.ok 16 data3_9 :=
  Block.pass (b := (Block.add (Block.part data4_9 3762 244) (Block.add data4_10 (Block.part data4_11 0 118)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_9 3762 244 (by decide +kernel)) (Block.ok.add holds4_10 (Block.ok.part holds4_11 0 118 (by decide +kernel))))

theorem holds3_8 : Block.ok 16 data3_8 :=
  Block.pass (b := (Block.add (Block.part data4_8 3392 614) (Block.part data4_9 0 3762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_8 3392 614 (by decide +kernel)) (Block.ok.part holds4_9 0 3762 (by decide +kernel)))

theorem holds3_7 : Block.ok 16 data3_7 :=
  Block.pass (b := (Block.add (Block.part data4_7 2960 1046) (Block.part data4_8 0 3392))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_7 2960 1046 (by decide +kernel)) (Block.ok.part holds4_8 0 3392 (by decide +kernel)))

theorem holds3_6 : Block.ok 16 data3_6 :=
  Block.pass (b := (Block.add (Block.part data4_6 2622 1385) (Block.part data4_7 0 2960))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_6 2622 1385 (by decide +kernel)) (Block.ok.part holds4_7 0 2960 (by decide +kernel)))

theorem holds3_5 : Block.ok 16 data3_5 :=
  Block.pass (b := (Block.add (Block.part data4_5 2114 1892) (Block.part data4_6 0 2622))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_5 2114 1892 (by decide +kernel)) (Block.ok.part holds4_6 0 2622 (by decide +kernel)))

theorem holds3_4 : Block.ok 16 data3_4 :=
  Block.pass (b := (Block.add (Block.part data4_4 1575 2431) (Block.part data4_5 0 2114))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_4 1575 2431 (by decide +kernel)) (Block.ok.part holds4_5 0 2114 (by decide +kernel)))

theorem holds3_3 : Block.ok 16 data3_3 :=
  Block.pass (b := (Block.add (Block.part data4_3 1133 2873) (Block.part data4_4 0 1575))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_3 1133 2873 (by decide +kernel)) (Block.ok.part holds4_4 0 1575 (by decide +kernel)))

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 727 3279) (Block.part data4_3 0 1133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 727 3279 (by decide +kernel)) (Block.ok.part holds4_3 0 1133 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 457 3549) (Block.part data4_2 0 727))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 457 3549 (by decide +kernel)) (Block.ok.part holds4_2 0 727 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 457 (by decide +kernel)))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_16 3486 450) data3_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 3486 450 (by decide +kernel)) holds3_17)

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_15 2908 1027) (Block.part data3_16 0 3486))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 2908 1027 (by decide +kernel)) (Block.ok.part holds3_16 0 3486 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_14 2338 1598) (Block.part data3_15 0 2908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 2338 1598 (by decide +kernel)) (Block.ok.part holds3_15 0 2908 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 1752 2183) (Block.part data3_14 0 2338))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 1752 2183 (by decide +kernel)) (Block.ok.part holds3_14 0 2338 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 1297 2639) (Block.part data3_13 0 1752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 1297 2639 (by decide +kernel)) (Block.ok.part holds3_13 0 1752 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 798 3137) (Block.part data3_12 0 1297))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 798 3137 (by decide +kernel)) (Block.ok.part holds3_12 0 1297 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 310 3626) (Block.part data3_11 0 798))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 310 3626 (by decide +kernel)) (Block.ok.part holds3_11 0 798 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 3791 145) (Block.add data3_9 (Block.part data3_10 0 310)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3791 145 (by decide +kernel)) (Block.ok.add holds3_9 (Block.ok.part holds3_10 0 310 (by decide +kernel))))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 3282 654) (Block.part data3_8 0 3791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3282 654 (by decide +kernel)) (Block.ok.part holds3_8 0 3791 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 2717 1218) (Block.part data3_7 0 3282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2717 1218 (by decide +kernel)) (Block.ok.part holds3_7 0 3282 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 2205 1731) (Block.part data3_6 0 2717))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2205 1731 (by decide +kernel)) (Block.ok.part holds3_6 0 2717 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1713 2222) (Block.part data3_5 0 2205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1713 2222 (by decide +kernel)) (Block.ok.part holds3_5 0 2205 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1353 2583) (Block.part data3_4 0 1713))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1353 2583 (by decide +kernel)) (Block.ok.part holds3_4 0 1713 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 904 3031) (Block.part data3_3 0 1353))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 904 3031 (by decide +kernel)) (Block.ok.part holds3_3 0 1353 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 449 3487) (Block.part data3_2 0 904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 449 3487 (by decide +kernel)) (Block.ok.part holds3_2 0 904 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 449))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 449 (by decide +kernel)))

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_14 3521 444) data2_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 3521 444 (by decide +kernel)) holds2_15)

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_13 3054 911) (Block.part data2_14 0 3521))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 3054 911 (by decide +kernel)) (Block.ok.part holds2_14 0 3521 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_12 2686 1279) (Block.part data2_13 0 3054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 2686 1279 (by decide +kernel)) (Block.ok.part holds2_13 0 3054 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_11 2226 1739) (Block.part data2_12 0 2686))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 2226 1739 (by decide +kernel)) (Block.ok.part holds2_12 0 2686 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 2002 1962) (Block.part data2_11 0 2226))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 2002 1962 (by decide +kernel)) (Block.ok.part holds2_11 0 2226 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 1894 2071) (Block.part data2_10 0 2002))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 1894 2071 (by decide +kernel)) (Block.ok.part holds2_10 0 2002 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 1732 2233) (Block.part data2_9 0 1894))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 1732 2233 (by decide +kernel)) (Block.ok.part holds2_9 0 1894 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 1542 2423) (Block.part data2_8 0 1732))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 1542 2423 (by decide +kernel)) (Block.ok.part holds2_8 0 1732 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 1325 2640) (Block.part data2_7 0 1542))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 1325 2640 (by decide +kernel)) (Block.ok.part holds2_7 0 1542 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 1076 2888) (Block.part data2_6 0 1325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 1076 2888 (by decide +kernel)) (Block.ok.part holds2_6 0 1325 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 917 3048) (Block.part data2_5 0 1076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 917 3048 (by decide +kernel)) (Block.ok.part holds2_5 0 1076 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 763 3202) (Block.part data2_4 0 917))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 763 3202 (by decide +kernel)) (Block.ok.part holds2_4 0 917 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 447 3518) (Block.part data2_3 0 763))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 447 3518 (by decide +kernel)) (Block.ok.part holds2_3 0 763 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 234 3731) (Block.part data2_2 0 447))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 234 3731 (by decide +kernel)) (Block.ok.part holds2_2 0 447 (by decide +kernel)))
