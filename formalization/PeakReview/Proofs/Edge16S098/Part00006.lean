module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S098.Data

/-! Terminal root 16. The kernel checks every transition on 164,979 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S098
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds34_0 : Block.ok 16 data34_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds33_0 : Block.ok 16 data33_0 :=
  Block.pass (b := data34_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds34_0

theorem holds32_0 : Block.ok 16 data32_0 :=
  Block.pass (b := data33_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds33_0

theorem holds31_0 : Block.ok 16 data31_0 :=
  Block.pass (b := data32_0) (pressureRule 16 domain) domain
    (by decide +kernel)
    holds32_0

theorem holds30_3 : Block.ok 16 data30_3 :=
  Block.pass (b := (Block.part data31_0 2846 776)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 2846 776 (by decide +kernel))

theorem holds30_2 : Block.ok 16 data30_2 :=
  Block.pass (b := (Block.part data31_0 1928 918)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 1928 918 (by decide +kernel))

theorem holds30_1 : Block.ok 16 data30_1 :=
  Block.pass (b := (Block.part data31_0 822 1106)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 822 1106 (by decide +kernel))

theorem holds30_0 : Block.ok 16 data30_0 :=
  Block.pass (b := (Block.part data31_0 0 822)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds31_0 0 822 (by decide +kernel))

theorem holds29_6 : Block.ok 16 data29_6 :=
  Block.pass (b := (Block.part data30_3 1141 2454)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_3 1141 2454 (by decide +kernel))

theorem holds29_5 : Block.ok 16 data29_5 :=
  Block.pass (b := (Block.add (Block.part data30_2 2331 1264) (Block.part data30_3 0 1141))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_2 2331 1264 (by decide +kernel)) (Block.ok.part holds30_3 0 1141 (by decide +kernel)))

theorem holds29_4 : Block.ok 16 data29_4 :=
  Block.pass (b := (Block.part data30_2 71 2260)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_2 71 2260 (by decide +kernel))

theorem holds29_3 : Block.ok 16 data29_3 :=
  Block.pass (b := (Block.add (Block.part data30_1 1156 2439) (Block.part data30_2 0 71))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_1 1156 2439 (by decide +kernel)) (Block.ok.part holds30_2 0 71 (by decide +kernel)))

theorem holds29_2 : Block.ok 16 data29_2 :=
  Block.pass (b := (Block.add (Block.part data30_0 2659 935) (Block.part data30_1 0 1156))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds30_0 2659 935 (by decide +kernel)) (Block.ok.part holds30_1 0 1156 (by decide +kernel)))

theorem holds29_1 : Block.ok 16 data29_1 :=
  Block.pass (b := (Block.part data30_0 1366 1293)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 1366 1293 (by decide +kernel))

theorem holds29_0 : Block.ok 16 data29_0 :=
  Block.pass (b := (Block.part data30_0 0 1366)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds30_0 0 1366 (by decide +kernel))

theorem holds28_10 : Block.ok 16 data28_10 :=
  Block.pass (b := (Block.part data29_6 204 3542)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_6 204 3542 (by decide +kernel))

theorem holds28_9 : Block.ok 16 data28_9 :=
  Block.pass (b := (Block.add (Block.part data29_5 791 2955) (Block.part data29_6 0 204))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_5 791 2955 (by decide +kernel)) (Block.ok.part holds29_6 0 204 (by decide +kernel)))

theorem holds28_8 : Block.ok 16 data28_8 :=
  Block.pass (b := (Block.add (Block.part data29_4 1882 1864) (Block.part data29_5 0 791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_4 1882 1864 (by decide +kernel)) (Block.ok.part holds29_5 0 791 (by decide +kernel)))

theorem holds28_7 : Block.ok 16 data28_7 :=
  Block.pass (b := (Block.add (Block.part data29_3 2847 899) (Block.part data29_4 0 1882))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_3 2847 899 (by decide +kernel)) (Block.ok.part holds29_4 0 1882 (by decide +kernel)))

theorem holds28_6 : Block.ok 16 data28_6 :=
  Block.pass (b := (Block.part data29_3 27 2820)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_3 27 2820 (by decide +kernel))

theorem holds28_5 : Block.ok 16 data28_5 :=
  Block.pass (b := (Block.add (Block.part data29_2 1131 2615) (Block.part data29_3 0 27))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_2 1131 2615 (by decide +kernel)) (Block.ok.part holds29_3 0 27 (by decide +kernel)))

theorem holds28_4 : Block.ok 16 data28_4 :=
  Block.pass (b := (Block.add (Block.part data29_1 2537 1209) (Block.part data29_2 0 1131))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_1 2537 1209 (by decide +kernel)) (Block.ok.part holds29_2 0 1131 (by decide +kernel)))

theorem holds28_3 : Block.ok 16 data28_3 :=
  Block.pass (b := (Block.part data29_1 899 1638)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_1 899 1638 (by decide +kernel))

theorem holds28_2 : Block.ok 16 data28_2 :=
  Block.pass (b := (Block.add (Block.part data29_0 2257 1488) (Block.part data29_1 0 899))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds29_0 2257 1488 (by decide +kernel)) (Block.ok.part holds29_1 0 899 (by decide +kernel)))

theorem holds28_1 : Block.ok 16 data28_1 :=
  Block.pass (b := (Block.part data29_0 869 1388)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 869 1388 (by decide +kernel))

theorem holds28_0 : Block.ok 16 data28_0 :=
  Block.pass (b := (Block.part data29_0 0 869)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds29_0 0 869 (by decide +kernel))

theorem holds27_16 : Block.ok 16 data27_16 :=
  Block.pass (b := (Block.part data28_10 272 3715)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_10 272 3715 (by decide +kernel))

theorem holds27_15 : Block.ok 16 data27_15 :=
  Block.pass (b := (Block.add (Block.part data28_9 665 3322) (Block.part data28_10 0 272))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_9 665 3322 (by decide +kernel)) (Block.ok.part holds28_10 0 272 (by decide +kernel)))

theorem holds27_14 : Block.ok 16 data27_14 :=
  Block.pass (b := (Block.add (Block.part data28_8 1634 2353) (Block.part data28_9 0 665))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_8 1634 2353 (by decide +kernel)) (Block.ok.part holds28_9 0 665 (by decide +kernel)))

theorem holds27_13 : Block.ok 16 data27_13 :=
  Block.pass (b := (Block.add (Block.part data28_7 2950 1037) (Block.part data28_8 0 1634))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_7 2950 1037 (by decide +kernel)) (Block.ok.part holds28_8 0 1634 (by decide +kernel)))

theorem holds27_12 : Block.ok 16 data27_12 :=
  Block.pass (b := (Block.add (Block.part data28_6 3933 54) (Block.part data28_7 0 2950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_6 3933 54 (by decide +kernel)) (Block.ok.part holds28_7 0 2950 (by decide +kernel)))

theorem holds27_11 : Block.ok 16 data27_11 :=
  Block.pass (b := (Block.part data28_6 825 3108)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_6 825 3108 (by decide +kernel))

theorem holds27_10 : Block.ok 16 data27_10 :=
  Block.pass (b := (Block.add (Block.part data28_5 2050 1936) (Block.part data28_6 0 825))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_5 2050 1936 (by decide +kernel)) (Block.ok.part holds28_6 0 825 (by decide +kernel)))

theorem holds27_9 : Block.ok 16 data27_9 :=
  Block.pass (b := (Block.add (Block.part data28_4 2980 1007) (Block.part data28_5 0 2050))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_4 2980 1007 (by decide +kernel)) (Block.ok.part holds28_5 0 2050 (by decide +kernel)))

theorem holds27_8 : Block.ok 16 data27_8 :=
  Block.pass (b := (Block.part data28_4 37 2943)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_4 37 2943 (by decide +kernel))

theorem holds27_7 : Block.ok 16 data27_7 :=
  Block.pass (b := (Block.add (Block.part data28_3 1478 2509) (Block.part data28_4 0 37))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_3 1478 2509 (by decide +kernel)) (Block.ok.part holds28_4 0 37 (by decide +kernel)))

theorem holds27_6 : Block.ok 16 data27_6 :=
  Block.pass (b := (Block.add (Block.part data28_2 3233 754) (Block.part data28_3 0 1478))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_2 3233 754 (by decide +kernel)) (Block.ok.part holds28_3 0 1478 (by decide +kernel)))

theorem holds27_5 : Block.ok 16 data27_5 :=
  Block.pass (b := (Block.part data28_2 562 2671)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_2 562 2671 (by decide +kernel))

theorem holds27_4 : Block.ok 16 data27_4 :=
  Block.pass (b := (Block.add (Block.part data28_1 2334 1653) (Block.part data28_2 0 562))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_1 2334 1653 (by decide +kernel)) (Block.ok.part holds28_2 0 562 (by decide +kernel)))

theorem holds27_3 : Block.ok 16 data27_3 :=
  Block.pass (b := (Block.part data28_1 657 1677)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_1 657 1677 (by decide +kernel))

theorem holds27_2 : Block.ok 16 data27_2 :=
  Block.pass (b := (Block.add (Block.part data28_0 2842 1144) (Block.part data28_1 0 657))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds28_0 2842 1144 (by decide +kernel)) (Block.ok.part holds28_1 0 657 (by decide +kernel)))

theorem holds27_1 : Block.ok 16 data27_1 :=
  Block.pass (b := (Block.part data28_0 986 1856)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 986 1856 (by decide +kernel))

theorem holds27_0 : Block.ok 16 data27_0 :=
  Block.pass (b := (Block.part data28_0 0 986)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds28_0 0 986 (by decide +kernel))

theorem holds26_24 : Block.ok 16 data26_24 :=
  Block.pass (b := (Block.part data27_16 251 3768)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds27_16 251 3768 (by decide +kernel))

theorem holds26_23 : Block.ok 16 data26_23 :=
  Block.pass (b := (Block.add (Block.part data27_15 345 3673) (Block.part data27_16 0 251))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds27_15 345 3673 (by decide +kernel)) (Block.ok.part holds27_16 0 251 (by decide +kernel)))
