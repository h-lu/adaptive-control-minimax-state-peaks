module

public import PeakReview.Proofs.Edge16S110S009.Part00020

/-! Terminal root 16. The kernel checks every transition on 166,229 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S110S009
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds7_18 : Block.ok 16 data7_18 :=
  Block.pass (b := (Block.add (Block.part data8_16 2354 1638) (Block.part data8_17 0 2171))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_16 2354 1638 (by decide +kernel)) (Block.ok.part holds8_17 0 2171 (by decide +kernel)))

theorem holds7_17 : Block.ok 16 data7_17 :=
  Block.pass (b := (Block.add (Block.part data8_15 2472 1520) (Block.part data8_16 0 2354))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_15 2472 1520 (by decide +kernel)) (Block.ok.part holds8_16 0 2354 (by decide +kernel)))

theorem holds7_16 : Block.ok 16 data7_16 :=
  Block.pass (b := (Block.add (Block.part data8_14 2804 1187) (Block.part data8_15 0 2472))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2804 1187 (by decide +kernel)) (Block.ok.part holds8_15 0 2472 (by decide +kernel)))

theorem holds7_15 : Block.ok 16 data7_15 :=
  Block.pass (b := (Block.add (Block.part data8_13 3031 961) (Block.part data8_14 0 2804))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 3031 961 (by decide +kernel)) (Block.ok.part holds8_14 0 2804 (by decide +kernel)))

theorem holds7_14 : Block.ok 16 data7_14 :=
  Block.pass (b := (Block.add (Block.part data8_12 3282 710) (Block.part data8_13 0 3031))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3282 710 (by decide +kernel)) (Block.ok.part holds8_13 0 3031 (by decide +kernel)))

theorem holds7_13 : Block.ok 16 data7_13 :=
  Block.pass (b := (Block.add (Block.part data8_11 3640 352) (Block.part data8_12 0 3282))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 3640 352 (by decide +kernel)) (Block.ok.part holds8_12 0 3282 (by decide +kernel)))

theorem holds7_12 : Block.ok 16 data7_12 :=
  Block.pass (b := (Block.part data8_11 73 3567)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_11 73 3567 (by decide +kernel))

theorem holds7_11 : Block.ok 16 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_10 547 3444) (Block.part data8_11 0 73))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 547 3444 (by decide +kernel)) (Block.ok.part holds8_11 0 73 (by decide +kernel)))

theorem holds7_10 : Block.ok 16 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_9 887 3105) (Block.part data8_10 0 547))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 887 3105 (by decide +kernel)) (Block.ok.part holds8_10 0 547 (by decide +kernel)))

theorem holds7_9 : Block.ok 16 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_8 1126 2866) (Block.part data8_9 0 887))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_8 1126 2866 (by decide +kernel)) (Block.ok.part holds8_9 0 887 (by decide +kernel)))

theorem holds7_8 : Block.ok 16 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_7 1440 2551) (Block.part data8_8 0 1126))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 1440 2551 (by decide +kernel)) (Block.ok.part holds8_8 0 1126 (by decide +kernel)))

theorem holds7_7 : Block.ok 16 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_6 1716 2276) (Block.part data8_7 0 1440))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 1716 2276 (by decide +kernel)) (Block.ok.part holds8_7 0 1440 (by decide +kernel)))

theorem holds7_6 : Block.ok 16 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_5 2029 1963) (Block.part data8_6 0 1716))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_5 2029 1963 (by decide +kernel)) (Block.ok.part holds8_6 0 1716 (by decide +kernel)))

theorem holds7_5 : Block.ok 16 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_4 2274 1718) (Block.part data8_5 0 2029))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2274 1718 (by decide +kernel)) (Block.ok.part holds8_5 0 2029 (by decide +kernel)))

theorem holds7_4 : Block.ok 16 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_3 2677 1314) (Block.part data8_4 0 2274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 2677 1314 (by decide +kernel)) (Block.ok.part holds8_4 0 2274 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_2 2890 1102) (Block.part data8_3 0 2677))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_2 2890 1102 (by decide +kernel)) (Block.ok.part holds8_3 0 2677 (by decide +kernel)))

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_1 3264 728) (Block.part data8_2 0 2890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 3264 728 (by decide +kernel)) (Block.ok.part holds8_2 0 2890 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_0 3567 424) (Block.part data8_1 0 3264))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_0 3567 424 (by decide +kernel)) (Block.ok.part holds8_1 0 3264 (by decide +kernel)))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.part data8_0 0 3567)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds8_0 0 3567 (by decide +kernel))

theorem holds6_36 : Block.ok 16 data6_36 :=
  Block.pass (b := (Block.add (Block.part data7_37 3896 88) data7_38)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_37 3896 88 (by decide +kernel)) holds7_38)

theorem holds6_35 : Block.ok 16 data6_35 :=
  Block.pass (b := (Block.add (Block.part data7_36 3818 165) (Block.part data7_37 0 3896))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_36 3818 165 (by decide +kernel)) (Block.ok.part holds7_37 0 3896 (by decide +kernel)))

theorem holds6_34 : Block.ok 16 data6_34 :=
  Block.pass (b := (Block.add (Block.part data7_35 3865 119) (Block.part data7_36 0 3818))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_35 3865 119 (by decide +kernel)) (Block.ok.part holds7_36 0 3818 (by decide +kernel)))

theorem holds6_33 : Block.ok 16 data6_33 :=
  Block.pass (b := (Block.add (Block.part data7_34 3815 168) (Block.part data7_35 0 3865))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_34 3815 168 (by decide +kernel)) (Block.ok.part holds7_35 0 3865 (by decide +kernel)))

theorem holds6_32 : Block.ok 16 data6_32 :=
  Block.pass (b := (Block.add (Block.part data7_33 3886 98) (Block.part data7_34 0 3815))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_33 3886 98 (by decide +kernel)) (Block.ok.part holds7_34 0 3815 (by decide +kernel)))

theorem holds6_31 : Block.ok 16 data6_31 :=
  Block.pass (b := (Block.add (Block.part data7_32 3436 547) (Block.part data7_33 0 3886))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_32 3436 547 (by decide +kernel)) (Block.ok.part holds7_33 0 3886 (by decide +kernel)))

theorem holds6_30 : Block.ok 16 data6_30 :=
  Block.pass (b := (Block.add (Block.part data7_31 3163 821) (Block.part data7_32 0 3436))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_31 3163 821 (by decide +kernel)) (Block.ok.part holds7_32 0 3436 (by decide +kernel)))

theorem holds6_29 : Block.ok 16 data6_29 :=
  Block.pass (b := (Block.add (Block.part data7_30 2929 1054) (Block.part data7_31 0 3163))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_30 2929 1054 (by decide +kernel)) (Block.ok.part holds7_31 0 3163 (by decide +kernel)))

theorem holds6_28 : Block.ok 16 data6_28 :=
  Block.pass (b := (Block.add (Block.part data7_29 2678 1306) (Block.part data7_30 0 2929))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_29 2678 1306 (by decide +kernel)) (Block.ok.part holds7_30 0 2929 (by decide +kernel)))

theorem holds6_27 : Block.ok 16 data6_27 :=
  Block.pass (b := (Block.add (Block.part data7_28 2411 1572) (Block.part data7_29 0 2678))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_28 2411 1572 (by decide +kernel)) (Block.ok.part holds7_29 0 2678 (by decide +kernel)))

theorem holds6_26 : Block.ok 16 data6_26 :=
  Block.pass (b := (Block.add (Block.part data7_27 2379 1605) (Block.part data7_28 0 2411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_27 2379 1605 (by decide +kernel)) (Block.ok.part holds7_28 0 2411 (by decide +kernel)))

theorem holds6_25 : Block.ok 16 data6_25 :=
  Block.pass (b := (Block.add (Block.part data7_26 1957 2026) (Block.part data7_27 0 2379))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_26 1957 2026 (by decide +kernel)) (Block.ok.part holds7_27 0 2379 (by decide +kernel)))

theorem holds6_24 : Block.ok 16 data6_24 :=
  Block.pass (b := (Block.add (Block.part data7_25 1599 2385) (Block.part data7_26 0 1957))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_25 1599 2385 (by decide +kernel)) (Block.ok.part holds7_26 0 1957 (by decide +kernel)))

theorem holds6_23 : Block.ok 16 data6_23 :=
  Block.pass (b := (Block.add (Block.part data7_24 1351 2632) (Block.part data7_25 0 1599))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_24 1351 2632 (by decide +kernel)) (Block.ok.part holds7_25 0 1599 (by decide +kernel)))

theorem holds6_22 : Block.ok 16 data6_22 :=
  Block.pass (b := (Block.add (Block.part data7_23 1101 2883) (Block.part data7_24 0 1351))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_23 1101 2883 (by decide +kernel)) (Block.ok.part holds7_24 0 1351 (by decide +kernel)))

theorem holds6_21 : Block.ok 16 data6_21 :=
  Block.pass (b := (Block.add (Block.part data7_22 817 3166) (Block.part data7_23 0 1101))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_22 817 3166 (by decide +kernel)) (Block.ok.part holds7_23 0 1101 (by decide +kernel)))

theorem holds6_20 : Block.ok 16 data6_20 :=
  Block.pass (b := (Block.add (Block.part data7_21 507 3477) (Block.part data7_22 0 817))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_21 507 3477 (by decide +kernel)) (Block.ok.part holds7_22 0 817 (by decide +kernel)))

theorem holds6_19 : Block.ok 16 data6_19 :=
  Block.pass (b := (Block.add (Block.part data7_20 194 3789) (Block.part data7_21 0 507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_20 194 3789 (by decide +kernel)) (Block.ok.part holds7_21 0 507 (by decide +kernel)))

theorem holds6_18 : Block.ok 16 data6_18 :=
  Block.pass (b := (Block.add (Block.part data7_18 3854 129) (Block.add data7_19 (Block.part data7_20 0 194)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_18 3854 129 (by decide +kernel)) (Block.ok.add holds7_19 (Block.ok.part holds7_20 0 194 (by decide +kernel))))

theorem holds6_17 : Block.ok 16 data6_17 :=
  Block.pass (b := (Block.add (Block.part data7_17 3600 384) (Block.part data7_18 0 3854))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_17 3600 384 (by decide +kernel)) (Block.ok.part holds7_18 0 3854 (by decide +kernel)))

theorem holds6_16 : Block.ok 16 data6_16 :=
  Block.pass (b := (Block.add (Block.part data7_16 3281 702) (Block.part data7_17 0 3600))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_16 3281 702 (by decide +kernel)) (Block.ok.part holds7_17 0 3600 (by decide +kernel)))

theorem holds6_15 : Block.ok 16 data6_15 :=
  Block.pass (b := (Block.add (Block.part data7_15 2926 1058) (Block.part data7_16 0 3281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_15 2926 1058 (by decide +kernel)) (Block.ok.part holds7_16 0 3281 (by decide +kernel)))

theorem holds6_14 : Block.ok 16 data6_14 :=
  Block.pass (b := (Block.add (Block.part data7_14 2513 1470) (Block.part data7_15 0 2926))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_14 2513 1470 (by decide +kernel)) (Block.ok.part holds7_15 0 2926 (by decide +kernel)))
