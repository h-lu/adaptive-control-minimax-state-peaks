module

public import PeakReview.Proofs.Edge16S103.Part00006

/-! Terminal root 16. The kernel checks every transition on 162,670 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S103
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds21_7 : Block.ok 16 data21_7 :=
  Block.pass (b := (Block.part data22_5 692 2427)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_5 692 2427 (by decide +kernel))

theorem holds21_6 : Block.ok 16 data21_6 :=
  Block.pass (b := (Block.add (Block.part data22_4 2011 1972) (Block.part data22_5 0 692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_4 2011 1972 (by decide +kernel)) (Block.ok.part holds22_5 0 692 (by decide +kernel)))

theorem holds21_5 : Block.ok 16 data21_5 :=
  Block.pass (b := (Block.add (Block.part data22_3 2951 1031) (Block.part data22_4 0 2011))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_3 2951 1031 (by decide +kernel)) (Block.ok.part holds22_4 0 2011 (by decide +kernel)))

theorem holds21_4 : Block.ok 16 data21_4 :=
  Block.pass (b := (Block.add (Block.part data22_2 3890 93) (Block.part data22_3 0 2951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_2 3890 93 (by decide +kernel)) (Block.ok.part holds22_3 0 2951 (by decide +kernel)))

theorem holds21_3 : Block.ok 16 data21_3 :=
  Block.pass (b := (Block.part data22_2 809 3081)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_2 809 3081 (by decide +kernel))

theorem holds21_2 : Block.ok 16 data21_2 :=
  Block.pass (b := (Block.add (Block.part data22_1 1802 2180) (Block.part data22_2 0 809))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_1 1802 2180 (by decide +kernel)) (Block.ok.part holds22_2 0 809 (by decide +kernel)))

theorem holds21_1 : Block.ok 16 data21_1 :=
  Block.pass (b := (Block.add (Block.part data22_0 2858 1124) (Block.part data22_1 0 1802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds22_0 2858 1124 (by decide +kernel)) (Block.ok.part holds22_1 0 1802 (by decide +kernel)))

theorem holds21_0 : Block.ok 16 data21_0 :=
  Block.pass (b := (Block.part data22_0 0 2858)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds22_0 0 2858 (by decide +kernel))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.part data21_12 1718 2140)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_12 1718 2140 (by decide +kernel))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_11 3073 785) (Block.part data21_12 0 1718))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3073 785 (by decide +kernel)) (Block.ok.part holds21_12 0 1718 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.part data21_11 601 2472)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_11 601 2472 (by decide +kernel))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_10 2109 1748) (Block.part data21_11 0 601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 2109 1748 (by decide +kernel)) (Block.ok.part holds21_11 0 601 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_9 3438 420) (Block.part data21_10 0 2109))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3438 420 (by decide +kernel)) (Block.ok.part holds21_10 0 2109 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.part data21_9 920 2518)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 920 2518 (by decide +kernel))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_8 2237 1621) (Block.part data21_9 0 920))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 2237 1621 (by decide +kernel)) (Block.ok.part holds21_9 0 920 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.add (Block.part data21_7 3557 300) (Block.part data21_8 0 2237))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 3557 300 (by decide +kernel)) (Block.ok.part holds21_8 0 2237 (by decide +kernel)))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.part data21_7 948 2609)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_7 948 2609 (by decide +kernel))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_6 1856 2002) (Block.part data21_7 0 948))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1856 2002 (by decide +kernel)) (Block.ok.part holds21_7 0 948 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_5 2583 1274) (Block.part data21_6 0 1856))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 2583 1274 (by decide +kernel)) (Block.ok.part holds21_6 0 1856 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_4 3204 654) (Block.part data21_5 0 2583))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 3204 654 (by decide +kernel)) (Block.ok.part holds21_5 0 2583 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_3 3842 16) (Block.part data21_4 0 3204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 3842 16 (by decide +kernel)) (Block.ok.part holds21_4 0 3204 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.part data21_3 640 3202)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_3 640 3202 (by decide +kernel))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 1259 2598) (Block.part data21_3 0 640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 1259 2598 (by decide +kernel)) (Block.ok.part holds21_3 0 640 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2047 1811) (Block.part data21_2 0 1259))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2047 1811 (by decide +kernel)) (Block.ok.part holds21_2 0 1259 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 2957 900) (Block.part data21_1 0 2047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 2957 900 (by decide +kernel)) (Block.ok.part holds21_1 0 2047 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 2957)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 2957 (by decide +kernel))

theorem holds19_21 : Block.ok 16 data19_21 :=
  Block.pass (b := (Block.part data20_17 1643 2255)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_17 1643 2255 (by decide +kernel))

theorem holds19_20 : Block.ok 16 data19_20 :=
  Block.pass (b := (Block.add (Block.part data20_16 2778 1120) (Block.part data20_17 0 1643))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_16 2778 1120 (by decide +kernel)) (Block.ok.part holds20_17 0 1643 (by decide +kernel)))

theorem holds19_19 : Block.ok 16 data19_19 :=
  Block.pass (b := (Block.add (Block.part data20_15 3631 266) (Block.part data20_16 0 2778))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_15 3631 266 (by decide +kernel)) (Block.ok.part holds20_16 0 2778 (by decide +kernel)))

theorem holds19_18 : Block.ok 16 data19_18 :=
  Block.pass (b := (Block.part data20_15 513 3118)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_15 513 3118 (by decide +kernel))

theorem holds19_17 : Block.ok 16 data19_17 :=
  Block.pass (b := (Block.add (Block.part data20_14 1038 2860) (Block.part data20_15 0 513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_14 1038 2860 (by decide +kernel)) (Block.ok.part holds20_15 0 513 (by decide +kernel)))

theorem holds19_16 : Block.ok 16 data19_16 :=
  Block.pass (b := (Block.add (Block.part data20_13 1596 2301) (Block.part data20_14 0 1038))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_13 1596 2301 (by decide +kernel)) (Block.ok.part holds20_14 0 1038 (by decide +kernel)))

theorem holds19_15 : Block.ok 16 data19_15 :=
  Block.pass (b := (Block.add (Block.part data20_12 2138 1760) (Block.part data20_13 0 1596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_12 2138 1760 (by decide +kernel)) (Block.ok.part holds20_13 0 1596 (by decide +kernel)))

theorem holds19_14 : Block.ok 16 data19_14 :=
  Block.pass (b := (Block.add (Block.part data20_11 2655 1242) (Block.part data20_12 0 2138))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_11 2655 1242 (by decide +kernel)) (Block.ok.part holds20_12 0 2138 (by decide +kernel)))

theorem holds19_13 : Block.ok 16 data19_13 :=
  Block.pass (b := (Block.add (Block.part data20_10 3399 499) (Block.part data20_11 0 2655))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_10 3399 499 (by decide +kernel)) (Block.ok.part holds20_11 0 2655 (by decide +kernel)))

theorem holds19_12 : Block.ok 16 data19_12 :=
  Block.pass (b := (Block.part data20_10 192 3207)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_10 192 3207 (by decide +kernel))

theorem holds19_11 : Block.ok 16 data19_11 :=
  Block.pass (b := (Block.add (Block.part data20_9 807 3090) (Block.part data20_10 0 192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_9 807 3090 (by decide +kernel)) (Block.ok.part holds20_10 0 192 (by decide +kernel)))

theorem holds19_10 : Block.ok 16 data19_10 :=
  Block.pass (b := (Block.add (Block.part data20_8 1441 2457) (Block.part data20_9 0 807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_8 1441 2457 (by decide +kernel)) (Block.ok.part holds20_9 0 807 (by decide +kernel)))

theorem holds19_9 : Block.ok 16 data19_9 :=
  Block.pass (b := (Block.add (Block.part data20_7 1873 2025) (Block.part data20_8 0 1441))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_7 1873 2025 (by decide +kernel)) (Block.ok.part holds20_8 0 1441 (by decide +kernel)))

theorem holds19_8 : Block.ok 16 data19_8 :=
  Block.pass (b := (Block.add (Block.part data20_6 2304 1593) (Block.part data20_7 0 1873))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_6 2304 1593 (by decide +kernel)) (Block.ok.part holds20_7 0 1873 (by decide +kernel)))

theorem holds19_7 : Block.ok 16 data19_7 :=
  Block.pass (b := (Block.add (Block.part data20_5 2725 1173) (Block.part data20_6 0 2304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_5 2725 1173 (by decide +kernel)) (Block.ok.part holds20_6 0 2304 (by decide +kernel)))

theorem holds19_6 : Block.ok 16 data19_6 :=
  Block.pass (b := (Block.add (Block.part data20_4 3285 612) (Block.part data20_5 0 2725))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_4 3285 612 (by decide +kernel)) (Block.ok.part holds20_5 0 2725 (by decide +kernel)))
