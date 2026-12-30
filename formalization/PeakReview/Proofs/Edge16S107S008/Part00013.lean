module

public import PeakReview.Proofs.Edge16S107S008.Part00006

/-! Terminal root 16. The kernel checks every transition on 166,438 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S008
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_25 : Block.ok 16 data7_25 :=
  Block.pass (b := (Block.add (Block.part data8_19 1275 2740) (Block.part data8_20 0 528))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_19 1275 2740 (by decide +kernel)) (Block.ok.part holds8_20 0 528 (by decide +kernel)))

theorem holds7_24 : Block.ok 16 data7_24 :=
  Block.pass (b := (Block.add (Block.part data8_18 1915 2101) (Block.part data8_19 0 1275))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_18 1915 2101 (by decide +kernel)) (Block.ok.part holds8_19 0 1275 (by decide +kernel)))

theorem holds7_23 : Block.ok 16 data7_23 :=
  Block.pass (b := (Block.add (Block.part data8_17 2513 1502) (Block.part data8_18 0 1915))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_17 2513 1502 (by decide +kernel)) (Block.ok.part holds8_18 0 1915 (by decide +kernel)))

theorem holds7_22 : Block.ok 16 data7_22 :=
  Block.pass (b := (Block.add (Block.part data8_16 3078 938) (Block.part data8_17 0 2513))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 3078 938 (by decide +kernel)) (Block.ok.part holds8_17 0 2513 (by decide +kernel)))

theorem holds7_21 : Block.ok 16 data7_21 :=
  Block.pass (b := (Block.add (Block.part data8_15 3824 191) (Block.part data8_16 0 3078))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 3824 191 (by decide +kernel)) (Block.ok.part holds8_16 0 3078 (by decide +kernel)))

theorem holds7_20 : Block.ok 16 data7_20 :=
  Block.pass (b := (Block.part data8_15 503 3321)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_15 503 3321 (by decide +kernel))

theorem holds7_19 : Block.ok 16 data7_19 :=
  Block.pass (b := (Block.add (Block.part data8_14 1239 2776) (Block.part data8_15 0 503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 1239 2776 (by decide +kernel)) (Block.ok.part holds8_15 0 503 (by decide +kernel)))

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_13 2219 1797) (Block.part data8_14 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 2219 1797 (by decide +kernel)) (Block.ok.part holds8_14 0 1239 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_12 3341 674) (Block.part data8_13 0 2219))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3341 674 (by decide +kernel)) (Block.ok.part holds8_13 0 2219 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.part data8_12 358 2983)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_12 358 2983 (by decide +kernel))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_11 1312 2704) (Block.part data8_12 0 358))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 1312 2704 (by decide +kernel)) (Block.ok.part holds8_12 0 358 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_10 2211 1804) (Block.part data8_11 0 1312))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2211 1804 (by decide +kernel)) (Block.ok.part holds8_11 0 1312 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_9 2985 1031) (Block.part data8_10 0 2211))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 2985 1031 (by decide +kernel)) (Block.ok.part holds8_10 0 2211 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.add (Block.part data8_8 3770 245) (Block.part data8_9 0 2985))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 3770 245 (by decide +kernel)) (Block.ok.part holds8_9 0 2985 (by decide +kernel)))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.part data8_8 690 3080)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_8 690 3080 (by decide +kernel))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_7 1654 2361) (Block.part data8_8 0 690))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1654 2361 (by decide +kernel)) (Block.ok.part holds8_8 0 690 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_6 2631 1385) (Block.part data8_7 0 1654))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2631 1385 (by decide +kernel)) (Block.ok.part holds8_7 0 1654 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_5 3758 257) (Block.part data8_6 0 2631))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 3758 257 (by decide +kernel)) (Block.ok.part holds8_6 0 2631 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.part data8_5 847 2911)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_5 847 2911 (by decide +kernel))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_4 2030 1986) (Block.part data8_5 0 847))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2030 1986 (by decide +kernel)) (Block.ok.part holds8_5 0 847 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_3 3166 849) (Block.part data8_4 0 2030))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 3166 849 (by decide +kernel)) (Block.ok.part holds8_4 0 2030 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.part data8_3 177 2989)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_3 177 2989 (by decide +kernel))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 1132 2884) (Block.part data8_3 0 177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 1132 2884 (by decide +kernel)) (Block.ok.part holds8_3 0 177 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 1969 2046) (Block.part data8_2 0 1132))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1969 2046 (by decide +kernel)) (Block.ok.part holds8_2 0 1132 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2785 1230) (Block.part data8_1 0 1969))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2785 1230 (by decide +kernel)) (Block.ok.part holds8_1 0 1969 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2785)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2785 (by decide +kernel))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_25 3659 307) data7_26)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 3659 307 (by decide +kernel)) holds7_26)

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_24 3437 529) (Block.part data7_25 0 3659))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 3437 529 (by decide +kernel)) (Block.ok.part holds7_25 0 3659 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_23 3296 670) (Block.part data7_24 0 3437))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 3296 670 (by decide +kernel)) (Block.ok.part holds7_24 0 3437 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_22 3178 788) (Block.part data7_23 0 3296))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 3178 788 (by decide +kernel)) (Block.ok.part holds7_23 0 3296 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_21 2962 1004) (Block.part data7_22 0 3178))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 2962 1004 (by decide +kernel)) (Block.ok.part holds7_22 0 3178 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_20 2807 1159) (Block.part data7_21 0 2962))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 2807 1159 (by decide +kernel)) (Block.ok.part holds7_21 0 2962 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_19 2696 1270) (Block.part data7_20 0 2807))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 2696 1270 (by decide +kernel)) (Block.ok.part holds7_20 0 2807 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_18 2563 1403) (Block.part data7_19 0 2696))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 2563 1403 (by decide +kernel)) (Block.ok.part holds7_19 0 2696 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_17 2440 1527) (Block.part data7_18 0 2563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 2440 1527 (by decide +kernel)) (Block.ok.part holds7_18 0 2563 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_16 2379 1587) (Block.part data7_17 0 2440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 2379 1587 (by decide +kernel)) (Block.ok.part holds7_17 0 2440 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_15 2298 1668) (Block.part data7_16 0 2379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2298 1668 (by decide +kernel)) (Block.ok.part holds7_16 0 2379 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_14 2258 1708) (Block.part data7_15 0 2298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2258 1708 (by decide +kernel)) (Block.ok.part holds7_15 0 2298 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_13 2133 1833) (Block.part data7_14 0 2258))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 2133 1833 (by decide +kernel)) (Block.ok.part holds7_14 0 2258 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_12 2085 1881) (Block.part data7_13 0 2133))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 2085 1881 (by decide +kernel)) (Block.ok.part holds7_13 0 2133 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_11 2298 1668) (Block.part data7_12 0 2085))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 2298 1668 (by decide +kernel)) (Block.ok.part holds7_12 0 2085 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_10 2739 1227) (Block.part data7_11 0 2298))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 2739 1227 (by decide +kernel)) (Block.ok.part holds7_11 0 2298 (by decide +kernel)))
