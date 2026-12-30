module

public import PeakReview.Proofs.Edge16S101S006.Part00006

/-! Terminal root 16. The kernel checks every transition on 164,173 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S006
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_22 : Block.ok 16 data9_22 :=
  Block.pass (b := (Block.part data10_15 1292 2503)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_15 1292 2503 (by decide +kernel))

theorem holds9_21 : Block.ok 16 data9_21 :=
  Block.pass (b := (Block.add (Block.part data10_14 2782 1013) (Block.part data10_15 0 1292))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 2782 1013 (by decide +kernel)) (Block.ok.part holds10_15 0 1292 (by decide +kernel)))

theorem holds9_20 : Block.ok 16 data9_20 :=
  Block.pass (b := (Block.part data10_14 378 2404)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_14 378 2404 (by decide +kernel))

theorem holds9_19 : Block.ok 16 data9_19 :=
  Block.pass (b := (Block.add (Block.part data10_13 1648 2147) (Block.part data10_14 0 378))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 1648 2147 (by decide +kernel)) (Block.ok.part holds10_14 0 378 (by decide +kernel)))

theorem holds9_18 : Block.ok 16 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_12 2754 1041) (Block.part data10_13 0 1648))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 2754 1041 (by decide +kernel)) (Block.ok.part holds10_13 0 1648 (by decide +kernel)))

theorem holds9_17 : Block.ok 16 data9_17 :=
  Block.pass (b := (Block.part data10_12 7 2747)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_12 7 2747 (by decide +kernel))

theorem holds9_16 : Block.ok 16 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_11 1023 2772) (Block.part data10_12 0 7))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 1023 2772 (by decide +kernel)) (Block.ok.part holds10_12 0 7 (by decide +kernel)))

theorem holds9_15 : Block.ok 16 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_10 1908 1887) (Block.part data10_11 0 1023))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 1908 1887 (by decide +kernel)) (Block.ok.part holds10_11 0 1023 (by decide +kernel)))

theorem holds9_14 : Block.ok 16 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_9 2857 938) (Block.part data10_10 0 1908))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 2857 938 (by decide +kernel)) (Block.ok.part holds10_10 0 1908 (by decide +kernel)))

theorem holds9_13 : Block.ok 16 data9_13 :=
  Block.pass (b := (Block.part data10_9 93 2764)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_9 93 2764 (by decide +kernel))

theorem holds9_12 : Block.ok 16 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_8 1304 2491) (Block.part data10_9 0 93))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 1304 2491 (by decide +kernel)) (Block.ok.part holds10_9 0 93 (by decide +kernel)))

theorem holds9_11 : Block.ok 16 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_7 2472 1323) (Block.part data10_8 0 1304))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 2472 1323 (by decide +kernel)) (Block.ok.part holds10_8 0 1304 (by decide +kernel)))

theorem holds9_10 : Block.ok 16 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_6 3584 211) (Block.part data10_7 0 2472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3584 211 (by decide +kernel)) (Block.ok.part holds10_7 0 2472 (by decide +kernel)))

theorem holds9_9 : Block.ok 16 data9_9 :=
  Block.pass (b := (Block.part data10_6 866 2718)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_6 866 2718 (by decide +kernel))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_5 1950 1845) (Block.part data10_6 0 866))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1950 1845 (by decide +kernel)) (Block.ok.part holds10_6 0 866 (by decide +kernel)))

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_4 3115 680) (Block.part data10_5 0 1950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3115 680 (by decide +kernel)) (Block.ok.part holds10_5 0 1950 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.part data10_4 640 2475)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_4 640 2475 (by decide +kernel))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_3 1985 1810) (Block.part data10_4 0 640))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 1985 1810 (by decide +kernel)) (Block.ok.part holds10_4 0 640 (by decide +kernel)))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_2 3040 755) (Block.part data10_3 0 1985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3040 755 (by decide +kernel)) (Block.ok.part holds10_3 0 1985 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.part data10_2 160 2880)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_2 160 2880 (by decide +kernel))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 1103 2692) (Block.part data10_2 0 160))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1103 2692 (by decide +kernel)) (Block.ok.part holds10_2 0 160 (by decide +kernel)))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 2326 1469) (Block.part data10_1 0 1103))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 2326 1469 (by decide +kernel)) (Block.ok.part holds10_1 0 1103 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 2326)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 2326 (by decide +kernel))

theorem holds8_27 : Block.ok 16 data8_27 :=
  Block.pass (b := (Block.part data9_22 745 3119)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_22 745 3119 (by decide +kernel))

theorem holds8_26 : Block.ok 16 data8_26 :=
  Block.pass (b := (Block.add (Block.part data9_21 1613 2250) (Block.part data9_22 0 745))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_21 1613 2250 (by decide +kernel)) (Block.ok.part holds9_22 0 745 (by decide +kernel)))

theorem holds8_25 : Block.ok 16 data8_25 :=
  Block.pass (b := (Block.add (Block.part data9_20 2571 1292) (Block.part data9_21 0 1613))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_20 2571 1292 (by decide +kernel)) (Block.ok.part holds9_21 0 1613 (by decide +kernel)))

theorem holds8_24 : Block.ok 16 data8_24 :=
  Block.pass (b := (Block.add (Block.part data9_19 3641 222) (Block.part data9_20 0 2571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_19 3641 222 (by decide +kernel)) (Block.ok.part holds9_20 0 2571 (by decide +kernel)))

theorem holds8_23 : Block.ok 16 data8_23 :=
  Block.pass (b := (Block.part data9_19 618 3023)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_19 618 3023 (by decide +kernel))

theorem holds8_22 : Block.ok 16 data8_22 :=
  Block.pass (b := (Block.add (Block.part data9_18 1402 2461) (Block.part data9_19 0 618))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_18 1402 2461 (by decide +kernel)) (Block.ok.part holds9_19 0 618 (by decide +kernel)))

theorem holds8_21 : Block.ok 16 data8_21 :=
  Block.pass (b := (Block.add (Block.part data9_17 2150 1713) (Block.part data9_18 0 1402))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 2150 1713 (by decide +kernel)) (Block.ok.part holds9_18 0 1402 (by decide +kernel)))

theorem holds8_20 : Block.ok 16 data8_20 :=
  Block.pass (b := (Block.add (Block.part data9_16 2951 912) (Block.part data9_17 0 2150))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 2951 912 (by decide +kernel)) (Block.ok.part holds9_17 0 2150 (by decide +kernel)))

theorem holds8_19 : Block.ok 16 data8_19 :=
  Block.pass (b := (Block.add (Block.part data9_15 3772 92) (Block.part data9_16 0 2951))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 3772 92 (by decide +kernel)) (Block.ok.part holds9_16 0 2951 (by decide +kernel)))

theorem holds8_18 : Block.ok 16 data8_18 :=
  Block.pass (b := (Block.part data9_15 578 3194)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_15 578 3194 (by decide +kernel))

theorem holds8_17 : Block.ok 16 data8_17 :=
  Block.pass (b := (Block.add (Block.part data9_14 1004 2859) (Block.part data9_15 0 578))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 1004 2859 (by decide +kernel)) (Block.ok.part holds9_15 0 578 (by decide +kernel)))

theorem holds8_16 : Block.ok 16 data8_16 :=
  Block.pass (b := (Block.add (Block.part data9_13 1677 2186) (Block.part data9_14 0 1004))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1677 2186 (by decide +kernel)) (Block.ok.part holds9_14 0 1004 (by decide +kernel)))

theorem holds8_15 : Block.ok 16 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_12 2342 1521) (Block.part data9_13 0 1677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 2342 1521 (by decide +kernel)) (Block.ok.part holds9_13 0 1677 (by decide +kernel)))

theorem holds8_14 : Block.ok 16 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_11 2977 886) (Block.part data9_12 0 2342))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2977 886 (by decide +kernel)) (Block.ok.part holds9_12 0 2342 (by decide +kernel)))

theorem holds8_13 : Block.ok 16 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_10 3567 296) (Block.part data9_11 0 2977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 3567 296 (by decide +kernel)) (Block.ok.part holds9_11 0 2977 (by decide +kernel)))

theorem holds8_12 : Block.ok 16 data8_12 :=
  Block.pass (b := (Block.part data9_10 242 3325)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds9_10 242 3325 (by decide +kernel))

theorem holds8_11 : Block.ok 16 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_9 697 3166) (Block.part data9_10 0 242))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 697 3166 (by decide +kernel)) (Block.ok.part holds9_10 0 242 (by decide +kernel)))

theorem holds8_10 : Block.ok 16 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_8 1235 2628) (Block.part data9_9 0 697))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1235 2628 (by decide +kernel)) (Block.ok.part holds9_9 0 697 (by decide +kernel)))

theorem holds8_9 : Block.ok 16 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_7 1833 2031) (Block.part data9_8 0 1235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1833 2031 (by decide +kernel)) (Block.ok.part holds9_8 0 1235 (by decide +kernel)))
