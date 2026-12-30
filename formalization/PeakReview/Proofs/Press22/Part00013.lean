module

public import PeakReview.Proofs.Press22.Part00006

/-! Terminal root 22. The kernel checks every transition on 168,372 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Press22
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds37_35 : Block.ok 22 data37_35 :=
  Block.pass (b := (Block.part data38_20 1675 2389)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_20 1675 2389 (by decide +kernel))

theorem holds37_34 : Block.ok 22 data37_34 :=
  Block.pass (b := (Block.add (Block.part data38_19 3006 1057) (Block.part data38_20 0 1675))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_19 3006 1057 (by decide +kernel)) (Block.ok.part holds38_20 0 1675 (by decide +kernel)))

theorem holds37_33 : Block.ok 22 data37_33 :=
  Block.pass (b := (Block.part data38_19 214 2792)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_19 214 2792 (by decide +kernel))

theorem holds37_32 : Block.ok 22 data37_32 :=
  Block.pass (b := (Block.add (Block.part data38_18 1284 2780) (Block.part data38_19 0 214))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_18 1284 2780 (by decide +kernel)) (Block.ok.part holds38_19 0 214 (by decide +kernel)))

theorem holds37_31 : Block.ok 22 data37_31 :=
  Block.pass (b := (Block.add (Block.part data38_17 2155 1908) (Block.part data38_18 0 1284))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_17 2155 1908 (by decide +kernel)) (Block.ok.part holds38_18 0 1284 (by decide +kernel)))

theorem holds37_30 : Block.ok 22 data37_30 :=
  Block.pass (b := (Block.add (Block.part data38_16 3272 792) (Block.part data38_17 0 2155))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_16 3272 792 (by decide +kernel)) (Block.ok.part holds38_17 0 2155 (by decide +kernel)))

theorem holds37_29 : Block.ok 22 data37_29 :=
  Block.pass (b := (Block.part data38_16 494 2778)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_16 494 2778 (by decide +kernel))

theorem holds37_28 : Block.ok 22 data37_28 :=
  Block.pass (b := (Block.add (Block.part data38_15 1472 2591) (Block.part data38_16 0 494))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_15 1472 2591 (by decide +kernel)) (Block.ok.part holds38_16 0 494 (by decide +kernel)))

theorem holds37_27 : Block.ok 22 data37_27 :=
  Block.pass (b := (Block.add (Block.part data38_14 1973 2090) (Block.part data38_15 0 1472))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_14 1973 2090 (by decide +kernel)) (Block.ok.part holds38_15 0 1472 (by decide +kernel)))

theorem holds37_26 : Block.ok 22 data37_26 :=
  Block.pass (b := (Block.add (Block.part data38_13 3801 263) (Block.part data38_14 0 1973))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_13 3801 263 (by decide +kernel)) (Block.ok.part holds38_14 0 1973 (by decide +kernel)))

theorem holds37_25 : Block.ok 22 data37_25 :=
  Block.pass (b := (Block.part data38_13 2038 1763)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_13 2038 1763 (by decide +kernel))

theorem holds37_24 : Block.ok 22 data37_24 :=
  Block.pass (b := (Block.part data38_13 364 1674)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_13 364 1674 (by decide +kernel))

theorem holds37_23 : Block.ok 22 data37_23 :=
  Block.pass (b := (Block.add (Block.part data38_12 2814 1249) (Block.part data38_13 0 364))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_12 2814 1249 (by decide +kernel)) (Block.ok.part holds38_13 0 364 (by decide +kernel)))

theorem holds37_22 : Block.ok 22 data37_22 :=
  Block.pass (b := (Block.part data38_12 468 2346)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_12 468 2346 (by decide +kernel))

theorem holds37_21 : Block.ok 22 data37_21 :=
  Block.pass (b := (Block.add (Block.part data38_11 2239 1825) (Block.part data38_12 0 468))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_11 2239 1825 (by decide +kernel)) (Block.ok.part holds38_12 0 468 (by decide +kernel)))

theorem holds37_20 : Block.ok 22 data37_20 :=
  Block.pass (b := (Block.part data38_11 18 2221)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_11 18 2221 (by decide +kernel))

theorem holds37_19 : Block.ok 22 data37_19 :=
  Block.pass (b := (Block.add (Block.part data38_10 1850 2213) (Block.part data38_11 0 18))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_10 1850 2213 (by decide +kernel)) (Block.ok.part holds38_11 0 18 (by decide +kernel)))

theorem holds37_18 : Block.ok 22 data37_18 :=
  Block.pass (b := (Block.add (Block.part data38_9 3805 259) (Block.part data38_10 0 1850))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_9 3805 259 (by decide +kernel)) (Block.ok.part holds38_10 0 1850 (by decide +kernel)))

theorem holds37_17 : Block.ok 22 data37_17 :=
  Block.pass (b := (Block.part data38_9 1961 1844)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_9 1961 1844 (by decide +kernel))

theorem holds37_16 : Block.ok 22 data37_16 :=
  Block.pass (b := (Block.add (Block.part data38_8 3885 178) (Block.part data38_9 0 1961))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_8 3885 178 (by decide +kernel)) (Block.ok.part holds38_9 0 1961 (by decide +kernel)))

theorem holds37_15 : Block.ok 22 data37_15 :=
  Block.pass (b := (Block.part data38_8 1717 2168)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_8 1717 2168 (by decide +kernel))

theorem holds37_14 : Block.ok 22 data37_14 :=
  Block.pass (b := (Block.add (Block.part data38_7 3439 624) (Block.part data38_8 0 1717))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_7 3439 624 (by decide +kernel)) (Block.ok.part holds38_8 0 1717 (by decide +kernel)))

theorem holds37_13 : Block.ok 22 data37_13 :=
  Block.pass (b := (Block.part data38_7 772 2667)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_7 772 2667 (by decide +kernel))

theorem holds37_12 : Block.ok 22 data37_12 :=
  Block.pass (b := (Block.add (Block.part data38_6 2276 1788) (Block.part data38_7 0 772))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_6 2276 1788 (by decide +kernel)) (Block.ok.part holds38_7 0 772 (by decide +kernel)))

theorem holds37_11 : Block.ok 22 data37_11 :=
  Block.pass (b := (Block.part data38_6 95 2181)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_6 95 2181 (by decide +kernel))

theorem holds37_10 : Block.ok 22 data37_10 :=
  Block.pass (b := (Block.add (Block.part data38_5 1967 2096) (Block.part data38_6 0 95))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_5 1967 2096 (by decide +kernel)) (Block.ok.part holds38_6 0 95 (by decide +kernel)))

theorem holds37_9 : Block.ok 22 data37_9 :=
  Block.pass (b := (Block.part data38_5 15 1952)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_5 15 1952 (by decide +kernel))

theorem holds37_8 : Block.ok 22 data37_8 :=
  Block.pass (b := (Block.add (Block.part data38_4 1733 2331) (Block.part data38_5 0 15))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_4 1733 2331 (by decide +kernel)) (Block.ok.part holds38_5 0 15 (by decide +kernel)))

theorem holds37_7 : Block.ok 22 data37_7 :=
  Block.pass (b := (Block.add (Block.part data38_3 3255 808) (Block.part data38_4 0 1733))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_3 3255 808 (by decide +kernel)) (Block.ok.part holds38_4 0 1733 (by decide +kernel)))

theorem holds37_6 : Block.ok 22 data37_6 :=
  Block.pass (b := (Block.part data38_3 743 2512)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_3 743 2512 (by decide +kernel))

theorem holds37_5 : Block.ok 22 data37_5 :=
  Block.pass (b := (Block.add (Block.part data38_2 2449 1615) (Block.part data38_3 0 743))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_2 2449 1615 (by decide +kernel)) (Block.ok.part holds38_3 0 743 (by decide +kernel)))

theorem holds37_4 : Block.ok 22 data37_4 :=
  Block.pass (b := (Block.part data38_2 270 2179)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_2 270 2179 (by decide +kernel))

theorem holds37_3 : Block.ok 22 data37_3 :=
  Block.pass (b := (Block.add (Block.part data38_1 2086 1977) (Block.part data38_2 0 270))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_1 2086 1977 (by decide +kernel)) (Block.ok.part holds38_2 0 270 (by decide +kernel)))

theorem holds37_2 : Block.ok 22 data37_2 :=
  Block.pass (b := (Block.add (Block.part data38_0 3969 94) (Block.part data38_1 0 2086))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds38_0 3969 94 (by decide +kernel)) (Block.ok.part holds38_1 0 2086 (by decide +kernel)))

theorem holds37_1 : Block.ok 22 data37_1 :=
  Block.pass (b := (Block.part data38_0 1891 2078)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_0 1891 2078 (by decide +kernel))

theorem holds37_0 : Block.ok 22 data37_0 :=
  Block.pass (b := (Block.part data38_0 0 1891)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds38_0 0 1891 (by decide +kernel))

theorem holds36_49 : Block.ok 22 data36_49 :=
  Block.pass (b := (Block.part data37_35 1434 2573)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_35 1434 2573 (by decide +kernel))

theorem holds36_48 : Block.ok 22 data36_48 :=
  Block.pass (b := (Block.add (Block.part data37_34 2302 1704) (Block.part data37_35 0 1434))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_34 2302 1704 (by decide +kernel)) (Block.ok.part holds37_35 0 1434 (by decide +kernel)))

theorem holds36_47 : Block.ok 22 data36_47 :=
  Block.pass (b := (Block.add (Block.part data37_33 3070 936) (Block.part data37_34 0 2302))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_33 3070 936 (by decide +kernel)) (Block.ok.part holds37_34 0 2302 (by decide +kernel)))

theorem holds36_46 : Block.ok 22 data36_46 :=
  Block.pass (b := (Block.add (Block.part data37_32 3875 131) (Block.part data37_33 0 3070))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_32 3875 131 (by decide +kernel)) (Block.ok.part holds37_33 0 3070 (by decide +kernel)))

theorem holds36_45 : Block.ok 22 data36_45 :=
  Block.pass (b := (Block.part data37_32 476 3399)) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.part holds37_32 476 3399 (by decide +kernel))

theorem holds36_44 : Block.ok 22 data36_44 :=
  Block.pass (b := (Block.add (Block.part data37_31 751 3255) (Block.part data37_32 0 476))) (pressureRule 22 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds37_31 751 3255 (by decide +kernel)) (Block.ok.part holds37_32 0 476 (by decide +kernel)))
