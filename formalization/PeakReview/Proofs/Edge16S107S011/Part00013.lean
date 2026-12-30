module

public import PeakReview.Proofs.Edge16S107S011.Part00006

/-! Terminal root 16. The kernel checks every transition on 165,635 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S107S011
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_1 3682 163) (Block.part data8_2 0 2355))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3682 163 (by decide +kernel)) (Block.ok.part holds8_2 0 2355 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.part data8_1 1209 2473)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_1 1209 2473 (by decide +kernel))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 2656 1189) (Block.part data8_1 0 1209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 2656 1189 (by decide +kernel)) (Block.ok.part holds8_1 0 1209 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 2656)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 2656 (by decide +kernel))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.part data7_22 83 3777)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_22 83 3777 (by decide +kernel))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_21 508 3352) (Block.part data7_22 0 83))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 508 3352 (by decide +kernel)) (Block.ok.part holds7_22 0 83 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_20 797 3062) (Block.part data7_21 0 508))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 797 3062 (by decide +kernel)) (Block.ok.part holds7_21 0 508 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_19 1117 2743) (Block.part data7_20 0 797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_19 1117 2743 (by decide +kernel)) (Block.ok.part holds7_20 0 797 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_18 1415 2444) (Block.part data7_19 0 1117))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 1415 2444 (by decide +kernel)) (Block.ok.part holds7_19 0 1117 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_17 1781 2079) (Block.part data7_18 0 1415))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 1781 2079 (by decide +kernel)) (Block.ok.part holds7_18 0 1415 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_16 2208 1651) (Block.part data7_17 0 1781))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 2208 1651 (by decide +kernel)) (Block.ok.part holds7_17 0 1781 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_15 2673 1187) (Block.part data7_16 0 2208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2673 1187 (by decide +kernel)) (Block.ok.part holds7_16 0 2208 (by decide +kernel)))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_14 3195 664) (Block.part data7_15 0 2673))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 3195 664 (by decide +kernel)) (Block.ok.part holds7_15 0 2673 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_13 3686 174) (Block.part data7_14 0 3195))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_13 3686 174 (by decide +kernel)) (Block.ok.part holds7_14 0 3195 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.part data7_13 210 3476)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_13 210 3476 (by decide +kernel))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_12 711 3148) (Block.part data7_13 0 210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_12 711 3148 (by decide +kernel)) (Block.ok.part holds7_13 0 210 (by decide +kernel)))

theorem holds6_13 : Block.ok 16 data6_13 :=
  Block.pass (b := (Block.add (Block.part data7_11 1218 2642) (Block.part data7_12 0 711))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_11 1218 2642 (by decide +kernel)) (Block.ok.part holds7_12 0 711 (by decide +kernel)))

theorem holds6_12 : Block.ok 16 data6_12 :=
  Block.pass (b := (Block.add (Block.part data7_10 1674 2185) (Block.part data7_11 0 1218))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_10 1674 2185 (by decide +kernel)) (Block.ok.part holds7_11 0 1218 (by decide +kernel)))

theorem holds6_11 : Block.ok 16 data6_11 :=
  Block.pass (b := (Block.add (Block.part data7_9 2281 1579) (Block.part data7_10 0 1674))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_9 2281 1579 (by decide +kernel)) (Block.ok.part holds7_10 0 1674 (by decide +kernel)))

theorem holds6_10 : Block.ok 16 data6_10 :=
  Block.pass (b := (Block.add (Block.part data7_8 2730 1129) (Block.part data7_9 0 2281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2730 1129 (by decide +kernel)) (Block.ok.part holds7_9 0 2281 (by decide +kernel)))

theorem holds6_9 : Block.ok 16 data6_9 :=
  Block.pass (b := (Block.add (Block.part data7_7 3056 804) (Block.part data7_8 0 2730))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 3056 804 (by decide +kernel)) (Block.ok.part holds7_8 0 2730 (by decide +kernel)))

theorem holds6_8 : Block.ok 16 data6_8 :=
  Block.pass (b := (Block.add (Block.part data7_6 3466 393) (Block.part data7_7 0 3056))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_6 3466 393 (by decide +kernel)) (Block.ok.part holds7_7 0 3056 (by decide +kernel)))

theorem holds6_7 : Block.ok 16 data6_7 :=
  Block.pass (b := (Block.part data7_6 128 3338)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_6 128 3338 (by decide +kernel))

theorem holds6_6 : Block.ok 16 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_5 604 3256) (Block.part data7_6 0 128))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 604 3256 (by decide +kernel)) (Block.ok.part holds7_6 0 128 (by decide +kernel)))

theorem holds6_5 : Block.ok 16 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_4 1170 2689) (Block.part data7_5 0 604))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1170 2689 (by decide +kernel)) (Block.ok.part holds7_5 0 604 (by decide +kernel)))

theorem holds6_4 : Block.ok 16 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_3 1701 2159) (Block.part data7_4 0 1170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_3 1701 2159 (by decide +kernel)) (Block.ok.part holds7_4 0 1170 (by decide +kernel)))

theorem holds6_3 : Block.ok 16 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_2 2239 1620) (Block.part data7_3 0 1701))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2239 1620 (by decide +kernel)) (Block.ok.part holds7_3 0 1701 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_1 2762 1098) (Block.part data7_2 0 2239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 2762 1098 (by decide +kernel)) (Block.ok.part holds7_2 0 2239 (by decide +kernel)))

theorem holds6_1 : Block.ok 16 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_0 3207 652) (Block.part data7_1 0 2762))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_0 3207 652 (by decide +kernel)) (Block.ok.part holds7_1 0 2762 (by decide +kernel)))

theorem holds6_0 : Block.ok 16 data6_0 :=
  Block.pass (b := (Block.part data7_0 0 3207)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds7_0 0 3207 (by decide +kernel))

theorem holds5_24 : Block.ok 16 data5_24 :=
  Block.pass (b := (Block.add (Block.part data6_24 3692 256) data6_25)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_24 3692 256 (by decide +kernel)) holds6_25)

theorem holds5_23 : Block.ok 16 data5_23 :=
  Block.pass (b := (Block.add (Block.part data6_23 3403 546) (Block.part data6_24 0 3692))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_23 3403 546 (by decide +kernel)) (Block.ok.part holds6_24 0 3692 (by decide +kernel)))

theorem holds5_22 : Block.ok 16 data5_22 :=
  Block.pass (b := (Block.add (Block.part data6_22 3261 687) (Block.part data6_23 0 3403))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_22 3261 687 (by decide +kernel)) (Block.ok.part holds6_23 0 3403 (by decide +kernel)))

theorem holds5_21 : Block.ok 16 data5_21 :=
  Block.pass (b := (Block.add (Block.part data6_21 3014 935) (Block.part data6_22 0 3261))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_21 3014 935 (by decide +kernel)) (Block.ok.part holds6_22 0 3261 (by decide +kernel)))

theorem holds5_20 : Block.ok 16 data5_20 :=
  Block.pass (b := (Block.add (Block.part data6_20 2749 1199) (Block.part data6_21 0 3014))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_20 2749 1199 (by decide +kernel)) (Block.ok.part holds6_21 0 3014 (by decide +kernel)))

theorem holds5_19 : Block.ok 16 data5_19 :=
  Block.pass (b := (Block.add (Block.part data6_19 2592 1357) (Block.part data6_20 0 2749))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_19 2592 1357 (by decide +kernel)) (Block.ok.part holds6_20 0 2749 (by decide +kernel)))

theorem holds5_18 : Block.ok 16 data5_18 :=
  Block.pass (b := (Block.add (Block.part data6_18 2380 1568) (Block.part data6_19 0 2592))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_18 2380 1568 (by decide +kernel)) (Block.ok.part holds6_19 0 2592 (by decide +kernel)))

theorem holds5_17 : Block.ok 16 data5_17 :=
  Block.pass (b := (Block.add (Block.part data6_17 2126 1823) (Block.part data6_18 0 2380))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_17 2126 1823 (by decide +kernel)) (Block.ok.part holds6_18 0 2380 (by decide +kernel)))

theorem holds5_16 : Block.ok 16 data5_16 :=
  Block.pass (b := (Block.add (Block.part data6_16 2047 1901) (Block.part data6_17 0 2126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_16 2047 1901 (by decide +kernel)) (Block.ok.part holds6_17 0 2126 (by decide +kernel)))

theorem holds5_15 : Block.ok 16 data5_15 :=
  Block.pass (b := (Block.add (Block.part data6_15 2033 1916) (Block.part data6_16 0 2047))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_15 2033 1916 (by decide +kernel)) (Block.ok.part holds6_16 0 2047 (by decide +kernel)))

theorem holds5_14 : Block.ok 16 data5_14 :=
  Block.pass (b := (Block.add (Block.part data6_14 1977 1971) (Block.part data6_15 0 2033))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_14 1977 1971 (by decide +kernel)) (Block.ok.part holds6_15 0 2033 (by decide +kernel)))

theorem holds5_13 : Block.ok 16 data5_13 :=
  Block.pass (b := (Block.add (Block.part data6_13 1890 2058) (Block.part data6_14 0 1977))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_13 1890 2058 (by decide +kernel)) (Block.ok.part holds6_14 0 1977 (by decide +kernel)))
