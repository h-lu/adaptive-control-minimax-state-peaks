module

public import PeakReview.Proofs.Edge16S027.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,200 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S027
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 946 2892) (Block.part data22_4 0 140))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 946 2892 (by decide +kernel)) (Block.ok.part holds22_4 0 140 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 2121 1717) (Block.part data22_3 0 946))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 2121 1717 (by decide +kernel)) (Block.ok.part holds22_3 0 946 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.add (Block.part data22_1 3219 619) (Block.part data22_2 0 2121))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 3219 619 (by decide +kernel)) (Block.ok.part holds22_2 0 2121 (by decide +kernel)))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.part data22_1 573 2646)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_1 573 2646 (by decide +kernel))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2026 1811) (Block.part data22_1 0 573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2026 1811 (by decide +kernel)) (Block.ok.part holds22_1 0 573 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2026)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2026 (by decide +kernel))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.part data21_13 1058 2765)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_13 1058 2765 (by decide +kernel))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_12 1787 2035) (Block.part data21_13 0 1058))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 1787 2035 (by decide +kernel)) (Block.ok.part holds21_13 0 1058 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_11 2584 1239) (Block.part data21_12 0 1787))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 2584 1239 (by decide +kernel)) (Block.ok.part holds21_12 0 1787 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_10 3241 581) (Block.part data21_11 0 2584))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3241 581 (by decide +kernel)) (Block.ok.part holds21_11 0 2584 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_9 3767 56) (Block.part data21_10 0 3241))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3767 56 (by decide +kernel)) (Block.ok.part holds21_10 0 3241 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.part data21_9 363 3404)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 363 3404 (by decide +kernel))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_8 854 2968) (Block.part data21_9 0 363))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 854 2968 (by decide +kernel)) (Block.ok.part holds21_9 0 363 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_7 1394 2429) (Block.part data21_8 0 854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 1394 2429 (by decide +kernel)) (Block.ok.part holds21_8 0 854 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 1867 1955) (Block.part data21_7 0 1394))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1867 1955 (by decide +kernel)) (Block.ok.part holds21_7 0 1394 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 2402 1421) (Block.part data21_6 0 1867))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2402 1421 (by decide +kernel)) (Block.ok.part holds21_6 0 1867 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 2966 856) (Block.part data21_5 0 2402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 2966 856 (by decide +kernel)) (Block.ok.part holds21_5 0 2402 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 3485 338) (Block.part data21_4 0 2966))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3485 338 (by decide +kernel)) (Block.ok.part holds21_4 0 2966 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_3 335 3150)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 335 3150 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1038 2784) (Block.part data21_3 0 335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1038 2784 (by decide +kernel)) (Block.ok.part holds21_3 0 335 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 1918 1905) (Block.part data21_2 0 1038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 1918 1905 (by decide +kernel)) (Block.ok.part holds21_2 0 1038 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2831 991) (Block.part data21_1 0 1918))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2831 991 (by decide +kernel)) (Block.ok.part holds21_1 0 1918 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2831)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2831 (by decide +kernel))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.part data20_16 1248 2735)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_16 1248 2735 (by decide +kernel))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.add (Block.part data20_15 2345 1638) (Block.part data20_16 0 1248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 2345 1638 (by decide +kernel)) (Block.ok.part holds20_16 0 1248 (by decide +kernel)))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_14 3308 674) (Block.part data20_15 0 2345))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 3308 674 (by decide +kernel)) (Block.ok.part holds20_15 0 2345 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.part data20_14 165 3143)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_14 165 3143 (by decide +kernel))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_13 908 3075) (Block.part data20_14 0 165))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 908 3075 (by decide +kernel)) (Block.ok.part holds20_14 0 165 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_12 1728 2255) (Block.part data20_13 0 908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 1728 2255 (by decide +kernel)) (Block.ok.part holds20_13 0 908 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_11 2440 1542) (Block.part data20_12 0 1728))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2440 1542 (by decide +kernel)) (Block.ok.part holds20_12 0 1728 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.add (Block.part data20_10 3003 980) (Block.part data20_11 0 2440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3003 980 (by decide +kernel)) (Block.ok.part holds20_11 0 2440 (by decide +kernel)))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 3509 474) (Block.part data20_10 0 3003))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 3509 474 (by decide +kernel)) (Block.ok.part holds20_10 0 3003 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 3974 8) (Block.part data20_9 0 3509))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 3974 8 (by decide +kernel)) (Block.ok.part holds20_9 0 3509 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.part data20_8 267 3707)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_8 267 3707 (by decide +kernel))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_7 724 3259) (Block.part data20_8 0 267))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 724 3259 (by decide +kernel)) (Block.ok.part holds20_8 0 267 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_6 1147 2836) (Block.part data20_7 0 724))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 1147 2836 (by decide +kernel)) (Block.ok.part holds20_7 0 724 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_5 1581 2401) (Block.part data20_6 0 1147))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 1581 2401 (by decide +kernel)) (Block.ok.part holds20_6 0 1147 (by decide +kernel)))

theorem holds19_5 : Block.ok 16 data19_5 :=
  Block.pass (b := (Block.add (Block.part data20_4 1958 2025) (Block.part data20_5 0 1581))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 1958 2025 (by decide +kernel)) (Block.ok.part holds20_5 0 1581 (by decide +kernel)))

theorem holds19_4 : Block.ok 16 data19_4 :=
  Block.pass (b := (Block.add (Block.part data20_3 2431 1552) (Block.part data20_4 0 1958))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_3 2431 1552 (by decide +kernel)) (Block.ok.part holds20_4 0 1958 (by decide +kernel)))

theorem holds19_3 : Block.ok 16 data19_3 :=
  Block.pass (b := (Block.add (Block.part data20_2 2786 1196) (Block.part data20_3 0 2431))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_2 2786 1196 (by decide +kernel)) (Block.ok.part holds20_3 0 2431 (by decide +kernel)))

theorem holds19_2 : Block.ok 16 data19_2 :=
  Block.pass (b := (Block.add (Block.part data20_1 3125 858) (Block.part data20_2 0 2786))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_1 3125 858 (by decide +kernel)) (Block.ok.part holds20_2 0 2786 (by decide +kernel)))

theorem holds19_1 : Block.ok 16 data19_1 :=
  Block.pass (b := (Block.add (Block.part data20_0 3613 369) (Block.part data20_1 0 3125))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_0 3613 369 (by decide +kernel)) (Block.ok.part holds20_1 0 3125 (by decide +kernel)))
