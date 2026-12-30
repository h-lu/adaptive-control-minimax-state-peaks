module

public import PeakReview.Proofs.Edge16S110S008.Part00041

/-! Terminal root 16. The kernel checks every transition on 161,487 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds3_2 : Block.ok 16 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 1586 2419) (Block.part data4_3 0 2431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 1586 2419 (by decide +kernel)) (Block.ok.part holds4_3 0 2431 (by decide +kernel)))

theorem holds3_1 : Block.ok 16 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 718 3286) (Block.part data4_2 0 1586))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 718 3286 (by decide +kernel)) (Block.ok.part holds4_2 0 1586 (by decide +kernel)))

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 718 (by decide +kernel)))

theorem holds2_17 : Block.ok 16 data2_17 :=
  Block.pass (b := (Block.add (Block.part data3_18 3609 398) data3_19)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_18 3609 398 (by decide +kernel)) holds3_19)

theorem holds2_16 : Block.ok 16 data2_16 :=
  Block.pass (b := (Block.add (Block.part data3_17 3256 752) (Block.part data3_18 0 3609))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_17 3256 752 (by decide +kernel)) (Block.ok.part holds3_18 0 3609 (by decide +kernel)))

theorem holds2_15 : Block.ok 16 data2_15 :=
  Block.pass (b := (Block.add (Block.part data3_16 2814 1193) (Block.part data3_17 0 3256))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_16 2814 1193 (by decide +kernel)) (Block.ok.part holds3_17 0 3256 (by decide +kernel)))

theorem holds2_14 : Block.ok 16 data2_14 :=
  Block.pass (b := (Block.add (Block.part data3_15 2435 1573) (Block.part data3_16 0 2814))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_15 2435 1573 (by decide +kernel)) (Block.ok.part holds3_16 0 2814 (by decide +kernel)))

theorem holds2_13 : Block.ok 16 data2_13 :=
  Block.pass (b := (Block.add (Block.part data3_14 1993 2014) (Block.part data3_15 0 2435))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_14 1993 2014 (by decide +kernel)) (Block.ok.part holds3_15 0 2435 (by decide +kernel)))

theorem holds2_12 : Block.ok 16 data2_12 :=
  Block.pass (b := (Block.add (Block.part data3_13 1503 2505) (Block.part data3_14 0 1993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_13 1503 2505 (by decide +kernel)) (Block.ok.part holds3_14 0 1993 (by decide +kernel)))

theorem holds2_11 : Block.ok 16 data2_11 :=
  Block.pass (b := (Block.add (Block.part data3_12 1038 2969) (Block.part data3_13 0 1503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_12 1038 2969 (by decide +kernel)) (Block.ok.part holds3_13 0 1503 (by decide +kernel)))

theorem holds2_10 : Block.ok 16 data2_10 :=
  Block.pass (b := (Block.add (Block.part data3_11 687 3321) (Block.part data3_12 0 1038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_11 687 3321 (by decide +kernel)) (Block.ok.part holds3_12 0 1038 (by decide +kernel)))

theorem holds2_9 : Block.ok 16 data2_9 :=
  Block.pass (b := (Block.add (Block.part data3_10 220 3787) (Block.part data3_11 0 687))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_10 220 3787 (by decide +kernel)) (Block.ok.part holds3_11 0 687 (by decide +kernel)))

theorem holds2_8 : Block.ok 16 data2_8 :=
  Block.pass (b := (Block.add (Block.part data3_8 3778 230) (Block.add data3_9 (Block.part data3_10 0 220)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_8 3778 230 (by decide +kernel)) (Block.ok.add holds3_9 (Block.ok.part holds3_10 0 220 (by decide +kernel))))

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 3301 706) (Block.part data3_8 0 3778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3301 706 (by decide +kernel)) (Block.ok.part holds3_8 0 3778 (by decide +kernel)))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 2809 1199) (Block.part data3_7 0 3301))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 2809 1199 (by decide +kernel)) (Block.ok.part holds3_7 0 3301 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 2333 1674) (Block.part data3_6 0 2809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2333 1674 (by decide +kernel)) (Block.ok.part holds3_6 0 2809 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 1808 2200) (Block.part data3_5 0 2333))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 1808 2200 (by decide +kernel)) (Block.ok.part holds3_5 0 2333 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1337 2670) (Block.part data3_4 0 1808))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1337 2670 (by decide +kernel)) (Block.ok.part holds3_4 0 1808 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 816 3192) (Block.part data3_3 0 1337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 816 3192 (by decide +kernel)) (Block.ok.part holds3_3 0 1337 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 372 3635) (Block.part data3_2 0 816))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 372 3635 (by decide +kernel)) (Block.ok.part holds3_2 0 816 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 372))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 372 (by decide +kernel)))

theorem holds1_15 : Block.ok 16 data1_15 :=
  Block.pass (b := (Block.add (Block.part data2_16 3387 435) data2_17)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_16 3387 435 (by decide +kernel)) holds2_17)

theorem holds1_14 : Block.ok 16 data1_14 :=
  Block.pass (b := (Block.add (Block.part data2_15 2722 1101) (Block.part data2_16 0 3387))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_15 2722 1101 (by decide +kernel)) (Block.ok.part holds2_16 0 3387 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_14 2084 1738) (Block.part data2_15 0 2722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_14 2084 1738 (by decide +kernel)) (Block.ok.part holds2_15 0 2722 (by decide +kernel)))

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.add (Block.part data2_13 1570 2253) (Block.part data2_14 0 2084))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_13 1570 2253 (by decide +kernel)) (Block.ok.part holds2_14 0 2084 (by decide +kernel)))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_12 984 2838) (Block.part data2_13 0 1570))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 984 2838 (by decide +kernel)) (Block.ok.part holds2_13 0 1570 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_11 607 3216) (Block.part data2_12 0 984))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 607 3216 (by decide +kernel)) (Block.ok.part holds2_12 0 984 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_10 182 3640) (Block.part data2_11 0 607))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 182 3640 (by decide +kernel)) (Block.ok.part holds2_11 0 607 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 3733 89) (Block.add data2_9 (Block.part data2_10 0 182)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 3733 89 (by decide +kernel)) (Block.ok.add holds2_9 (Block.ok.part holds2_10 0 182 (by decide +kernel))))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 3299 524) (Block.part data2_8 0 3733))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 3299 524 (by decide +kernel)) (Block.ok.part holds2_8 0 3733 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 2951 871) (Block.part data2_7 0 3299))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 2951 871 (by decide +kernel)) (Block.ok.part holds2_7 0 3299 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 2541 1282) (Block.part data2_6 0 2951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 2541 1282 (by decide +kernel)) (Block.ok.part holds2_6 0 2951 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_4 1987 1835) (Block.part data2_5 0 2541))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_4 1987 1835 (by decide +kernel)) (Block.ok.part holds2_5 0 2541 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_3 1496 2327) (Block.part data2_4 0 1987))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 1496 2327 (by decide +kernel)) (Block.ok.part holds2_4 0 1987 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_2 986 2836) (Block.part data2_3 0 1496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 986 2836 (by decide +kernel)) (Block.ok.part holds2_3 0 1496 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 584 3239) (Block.part data2_2 0 986))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 584 3239 (by decide +kernel)) (Block.ok.part holds2_2 0 986 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 584 (by decide +kernel)))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_14 2865 946) data1_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_14 2865 946 (by decide +kernel)) holds1_15)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_13 1979 1831) (Block.part data1_14 0 2865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_13 1979 1831 (by decide +kernel)) (Block.ok.part holds1_14 0 2865 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_12 1034 2777) (Block.part data1_13 0 1979))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 1034 2777 (by decide +kernel)) (Block.ok.part holds1_13 0 1979 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_11 127 3684) (Block.part data1_12 0 1034))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 127 3684 (by decide +kernel)) (Block.ok.part holds1_12 0 1034 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_9 3210 601) (Block.add data1_10 (Block.part data1_11 0 127)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 3210 601 (by decide +kernel)) (Block.ok.add holds1_10 (Block.ok.part holds1_11 0 127 (by decide +kernel))))
