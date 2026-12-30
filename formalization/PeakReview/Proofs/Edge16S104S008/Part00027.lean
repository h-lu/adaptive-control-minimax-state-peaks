module

public import PeakReview.Proofs.Edge16S104S008.Part00020

/-! Terminal root 16. The kernel checks every transition on 167,097 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S104S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_16 995 2950) (Block.part data6_17 0 1665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 995 2950 (by decide +kernel)) (Block.ok.part holds6_17 0 1665 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_15 355 3589) (Block.part data6_16 0 995))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 355 3589 (by decide +kernel)) (Block.ok.part holds6_16 0 995 (by decide +kernel)))

theorem holds5_12 : Block.ok 16 data5_12 :=
  Block.pass (b := (Block.add (Block.part data6_13 3617 328) (Block.add data6_14 (Block.part data6_15 0 355)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 3617 328 (by decide +kernel)) (Block.ok.add holds6_14 (Block.ok.part holds6_15 0 355 (by decide +kernel))))

theorem holds5_11 : Block.ok 16 data5_11 :=
  Block.pass (b := (Block.add (Block.part data6_12 2913 1031) (Block.part data6_13 0 3617))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_12 2913 1031 (by decide +kernel)) (Block.ok.part holds6_13 0 3617 (by decide +kernel)))

theorem holds5_10 : Block.ok 16 data5_10 :=
  Block.pass (b := (Block.add (Block.part data6_11 2076 1869) (Block.part data6_12 0 2913))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_11 2076 1869 (by decide +kernel)) (Block.ok.part holds6_12 0 2913 (by decide +kernel)))

theorem holds5_9 : Block.ok 16 data5_9 :=
  Block.pass (b := (Block.add (Block.part data6_10 1222 2722) (Block.part data6_11 0 2076))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_10 1222 2722 (by decide +kernel)) (Block.ok.part holds6_11 0 2076 (by decide +kernel)))

theorem holds5_8 : Block.ok 16 data5_8 :=
  Block.pass (b := (Block.add (Block.part data6_9 576 3369) (Block.part data6_10 0 1222))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_9 576 3369 (by decide +kernel)) (Block.ok.part holds6_10 0 1222 (by decide +kernel)))

theorem holds5_7 : Block.ok 16 data5_7 :=
  Block.pass (b := (Block.add (Block.part data6_7 3832 113) (Block.add data6_8 (Block.part data6_9 0 576)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_7 3832 113 (by decide +kernel)) (Block.ok.add holds6_8 (Block.ok.part holds6_9 0 576 (by decide +kernel))))

theorem holds5_6 : Block.ok 16 data5_6 :=
  Block.pass (b := (Block.add (Block.part data6_6 3206 738) (Block.part data6_7 0 3832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_6 3206 738 (by decide +kernel)) (Block.ok.part holds6_7 0 3832 (by decide +kernel)))

theorem holds5_5 : Block.ok 16 data5_5 :=
  Block.pass (b := (Block.add (Block.part data6_5 2577 1368) (Block.part data6_6 0 3206))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2577 1368 (by decide +kernel)) (Block.ok.part holds6_6 0 3206 (by decide +kernel)))

theorem holds5_4 : Block.ok 16 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_4 2070 1874) (Block.part data6_5 0 2577))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 2070 1874 (by decide +kernel)) (Block.ok.part holds6_5 0 2577 (by decide +kernel)))

theorem holds5_3 : Block.ok 16 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_3 1520 2425) (Block.part data6_4 0 2070))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_3 1520 2425 (by decide +kernel)) (Block.ok.part holds6_4 0 2070 (by decide +kernel)))

theorem holds5_2 : Block.ok 16 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 1088 2856) (Block.part data6_3 0 1520))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 1088 2856 (by decide +kernel)) (Block.ok.part holds6_3 0 1520 (by decide +kernel)))

theorem holds5_1 : Block.ok 16 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 511 3434) (Block.part data6_2 0 1088))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 511 3434 (by decide +kernel)) (Block.ok.part holds6_2 0 1088 (by decide +kernel)))

theorem holds5_0 : Block.ok 16 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 511))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 511 (by decide +kernel)))

theorem holds4_20 : Block.ok 16 data4_20 :=
  Block.pass (b := (Block.add (Block.part data5_24 3128 810) data5_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_24 3128 810 (by decide +kernel)) holds5_25)

theorem holds4_19 : Block.ok 16 data4_19 :=
  Block.pass (b := (Block.add (Block.part data5_23 2328 1610) (Block.part data5_24 0 3128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_23 2328 1610 (by decide +kernel)) (Block.ok.part holds5_24 0 3128 (by decide +kernel)))

theorem holds4_18 : Block.ok 16 data4_18 :=
  Block.pass (b := (Block.add (Block.part data5_22 1549 2388) (Block.part data5_23 0 2328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_22 1549 2388 (by decide +kernel)) (Block.ok.part holds5_23 0 2328 (by decide +kernel)))

theorem holds4_17 : Block.ok 16 data4_17 :=
  Block.pass (b := (Block.add (Block.part data5_21 716 3222) (Block.part data5_22 0 1549))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_21 716 3222 (by decide +kernel)) (Block.ok.part holds5_22 0 1549 (by decide +kernel)))

theorem holds4_16 : Block.ok 16 data4_16 :=
  Block.pass (b := (Block.add (Block.part data5_19 3660 278) (Block.add data5_20 (Block.part data5_21 0 716)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_19 3660 278 (by decide +kernel)) (Block.ok.add holds5_20 (Block.ok.part holds5_21 0 716 (by decide +kernel))))

theorem holds4_15 : Block.ok 16 data4_15 :=
  Block.pass (b := (Block.add (Block.part data5_18 2671 1266) (Block.part data5_19 0 3660))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_18 2671 1266 (by decide +kernel)) (Block.ok.part holds5_19 0 3660 (by decide +kernel)))

theorem holds4_14 : Block.ok 16 data4_14 :=
  Block.pass (b := (Block.add (Block.part data5_17 1696 2242) (Block.part data5_18 0 2671))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_17 1696 2242 (by decide +kernel)) (Block.ok.part holds5_18 0 2671 (by decide +kernel)))

theorem holds4_13 : Block.ok 16 data4_13 :=
  Block.pass (b := (Block.add (Block.part data5_16 824 3114) (Block.part data5_17 0 1696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_16 824 3114 (by decide +kernel)) (Block.ok.part holds5_17 0 1696 (by decide +kernel)))

theorem holds4_12 : Block.ok 16 data4_12 :=
  Block.pass (b := (Block.add (Block.part data5_14 3811 126) (Block.add data5_15 (Block.part data5_16 0 824)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_14 3811 126 (by decide +kernel)) (Block.ok.add holds5_15 (Block.ok.part holds5_16 0 824 (by decide +kernel))))

theorem holds4_11 : Block.ok 16 data4_11 :=
  Block.pass (b := (Block.add (Block.part data5_13 2807 1131) (Block.part data5_14 0 3811))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_13 2807 1131 (by decide +kernel)) (Block.ok.part holds5_14 0 3811 (by decide +kernel)))

theorem holds4_10 : Block.ok 16 data4_10 :=
  Block.pass (b := (Block.add (Block.part data5_12 1962 1976) (Block.part data5_13 0 2807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_12 1962 1976 (by decide +kernel)) (Block.ok.part holds5_13 0 2807 (by decide +kernel)))

theorem holds4_9 : Block.ok 16 data4_9 :=
  Block.pass (b := (Block.add (Block.part data5_11 946 2991) (Block.part data5_12 0 1962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_11 946 2991 (by decide +kernel)) (Block.ok.part holds5_12 0 1962 (by decide +kernel)))

theorem holds4_8 : Block.ok 16 data4_8 :=
  Block.pass (b := (Block.add (Block.part data5_9 3829 109) (Block.add data5_10 (Block.part data5_11 0 946)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_9 3829 109 (by decide +kernel)) (Block.ok.add holds5_10 (Block.ok.part holds5_11 0 946 (by decide +kernel))))

theorem holds4_7 : Block.ok 16 data4_7 :=
  Block.pass (b := (Block.add (Block.part data5_8 2817 1121) (Block.part data5_9 0 3829))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_8 2817 1121 (by decide +kernel)) (Block.ok.part holds5_9 0 3829 (by decide +kernel)))

theorem holds4_6 : Block.ok 16 data4_6 :=
  Block.pass (b := (Block.add (Block.part data5_7 1902 2035) (Block.part data5_8 0 2817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_7 1902 2035 (by decide +kernel)) (Block.ok.part holds5_8 0 2817 (by decide +kernel)))

theorem holds4_5 : Block.ok 16 data4_5 :=
  Block.pass (b := (Block.add (Block.part data5_6 1010 2928) (Block.part data5_7 0 1902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_6 1010 2928 (by decide +kernel)) (Block.ok.part holds5_7 0 1902 (by decide +kernel)))

theorem holds4_4 : Block.ok 16 data4_4 :=
  Block.pass (b := (Block.add (Block.part data5_4 3854 84) (Block.add data5_5 (Block.part data5_6 0 1010)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_4 3854 84 (by decide +kernel)) (Block.ok.add holds5_5 (Block.ok.part holds5_6 0 1010 (by decide +kernel))))

theorem holds4_3 : Block.ok 16 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2854 1083) (Block.part data5_4 0 3854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2854 1083 (by decide +kernel)) (Block.ok.part holds5_4 0 3854 (by decide +kernel)))

theorem holds4_2 : Block.ok 16 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 1868 2070) (Block.part data5_3 0 2854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 1868 2070 (by decide +kernel)) (Block.ok.part holds5_3 0 2854 (by decide +kernel)))

theorem holds4_1 : Block.ok 16 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 985 2953) (Block.part data5_2 0 1868))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 985 2953 (by decide +kernel)) (Block.ok.part holds5_2 0 1868 (by decide +kernel)))

theorem holds4_0 : Block.ok 16 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 985 (by decide +kernel)))

theorem holds3_17 : Block.ok 16 data3_17 :=
  Block.pass (b := (Block.add (Block.part data4_19 3390 633) data4_20)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_19 3390 633 (by decide +kernel)) holds4_20)

theorem holds3_16 : Block.ok 16 data3_16 :=
  Block.pass (b := (Block.add (Block.part data4_18 2682 1341) (Block.part data4_19 0 3390))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_18 2682 1341 (by decide +kernel)) (Block.ok.part holds4_19 0 3390 (by decide +kernel)))

theorem holds3_15 : Block.ok 16 data3_15 :=
  Block.pass (b := (Block.add (Block.part data4_17 2111 1912) (Block.part data4_18 0 2682))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_17 2111 1912 (by decide +kernel)) (Block.ok.part holds4_18 0 2682 (by decide +kernel)))

theorem holds3_14 : Block.ok 16 data3_14 :=
  Block.pass (b := (Block.add (Block.part data4_16 1543 2479) (Block.part data4_17 0 2111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_16 1543 2479 (by decide +kernel)) (Block.ok.part holds4_17 0 2111 (by decide +kernel)))

theorem holds3_13 : Block.ok 16 data3_13 :=
  Block.pass (b := (Block.add (Block.part data4_15 818 3205) (Block.part data4_16 0 1543))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_15 818 3205 (by decide +kernel)) (Block.ok.part holds4_16 0 1543 (by decide +kernel)))

theorem holds3_12 : Block.ok 16 data3_12 :=
  Block.pass (b := (Block.add (Block.part data4_14 78 3945) (Block.part data4_15 0 818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_14 78 3945 (by decide +kernel)) (Block.ok.part holds4_15 0 818 (by decide +kernel)))
