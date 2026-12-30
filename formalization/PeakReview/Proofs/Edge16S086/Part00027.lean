module

public import PeakReview.Proofs.Edge16S086.Part00020

/-! Terminal root 16. The kernel checks every transition on 168,603 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S086
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds20_34 : Block.ok 16 data20_34 :=
  Block.pass (b := (Block.add (Block.part data21_31 1676 2314) (Block.part data21_32 0 1337))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_31 1676 2314 (by decide +kernel)) (Block.ok.part holds21_32 0 1337 (by decide +kernel)))

theorem holds20_33 : Block.ok 16 data20_33 :=
  Block.pass (b := (Block.add (Block.part data21_30 1898 2093) (Block.part data21_31 0 1676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_30 1898 2093 (by decide +kernel)) (Block.ok.part holds21_31 0 1676 (by decide +kernel)))

theorem holds20_32 : Block.ok 16 data20_32 :=
  Block.pass (b := (Block.add (Block.part data21_29 2061 1929) (Block.part data21_30 0 1898))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_29 2061 1929 (by decide +kernel)) (Block.ok.part holds21_30 0 1898 (by decide +kernel)))

theorem holds20_31 : Block.ok 16 data20_31 :=
  Block.pass (b := (Block.add (Block.part data21_28 2274 1717) (Block.part data21_29 0 2061))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_28 2274 1717 (by decide +kernel)) (Block.ok.part holds21_29 0 2061 (by decide +kernel)))

theorem holds20_30 : Block.ok 16 data20_30 :=
  Block.pass (b := (Block.add (Block.part data21_27 2576 1414) (Block.part data21_28 0 2274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_27 2576 1414 (by decide +kernel)) (Block.ok.part holds21_28 0 2274 (by decide +kernel)))

theorem holds20_29 : Block.ok 16 data20_29 :=
  Block.pass (b := (Block.add (Block.part data21_26 2832 1159) (Block.part data21_27 0 2576))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_26 2832 1159 (by decide +kernel)) (Block.ok.part holds21_27 0 2576 (by decide +kernel)))

theorem holds20_28 : Block.ok 16 data20_28 :=
  Block.pass (b := (Block.add (Block.part data21_25 2998 992) (Block.part data21_26 0 2832))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_25 2998 992 (by decide +kernel)) (Block.ok.part holds21_26 0 2832 (by decide +kernel)))

theorem holds20_27 : Block.ok 16 data20_27 :=
  Block.pass (b := (Block.add (Block.part data21_24 3208 783) (Block.part data21_25 0 2998))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_24 3208 783 (by decide +kernel)) (Block.ok.part holds21_25 0 2998 (by decide +kernel)))

theorem holds20_26 : Block.ok 16 data20_26 :=
  Block.pass (b := (Block.add (Block.part data21_23 3516 474) (Block.part data21_24 0 3208))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_23 3516 474 (by decide +kernel)) (Block.ok.part holds21_24 0 3208 (by decide +kernel)))

theorem holds20_25 : Block.ok 16 data20_25 :=
  Block.pass (b := (Block.add (Block.part data21_22 3706 285) (Block.part data21_23 0 3516))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_22 3706 285 (by decide +kernel)) (Block.ok.part holds21_23 0 3516 (by decide +kernel)))

theorem holds20_24 : Block.ok 16 data20_24 :=
  Block.pass (b := (Block.add (Block.part data21_21 3873 117) (Block.part data21_22 0 3706))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_21 3873 117 (by decide +kernel)) (Block.ok.part holds21_22 0 3706 (by decide +kernel)))

theorem holds20_23 : Block.ok 16 data20_23 :=
  Block.pass (b := (Block.part data21_21 248 3625)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_21 248 3625 (by decide +kernel))

theorem holds20_22 : Block.ok 16 data20_22 :=
  Block.pass (b := (Block.add (Block.part data21_20 410 3581) (Block.part data21_21 0 248))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_20 410 3581 (by decide +kernel)) (Block.ok.part holds21_21 0 248 (by decide +kernel)))

theorem holds20_21 : Block.ok 16 data20_21 :=
  Block.pass (b := (Block.add (Block.part data21_19 722 3268) (Block.part data21_20 0 410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_19 722 3268 (by decide +kernel)) (Block.ok.part holds21_20 0 410 (by decide +kernel)))

theorem holds20_20 : Block.ok 16 data20_20 :=
  Block.pass (b := (Block.add (Block.part data21_18 1166 2825) (Block.part data21_19 0 722))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_18 1166 2825 (by decide +kernel)) (Block.ok.part holds21_19 0 722 (by decide +kernel)))

theorem holds20_19 : Block.ok 16 data20_19 :=
  Block.pass (b := (Block.add (Block.part data21_17 1544 2447) (Block.part data21_18 0 1166))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_17 1544 2447 (by decide +kernel)) (Block.ok.part holds21_18 0 1166 (by decide +kernel)))

theorem holds20_18 : Block.ok 16 data20_18 :=
  Block.pass (b := (Block.add (Block.part data21_16 1902 2088) (Block.part data21_17 0 1544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_16 1902 2088 (by decide +kernel)) (Block.ok.part holds21_17 0 1544 (by decide +kernel)))

theorem holds20_17 : Block.ok 16 data20_17 :=
  Block.pass (b := (Block.add (Block.part data21_15 2055 1936) (Block.part data21_16 0 1902))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_15 2055 1936 (by decide +kernel)) (Block.ok.part holds21_16 0 1902 (by decide +kernel)))

theorem holds20_16 : Block.ok 16 data20_16 :=
  Block.pass (b := (Block.add (Block.part data21_14 2177 1813) (Block.part data21_15 0 2055))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_14 2177 1813 (by decide +kernel)) (Block.ok.part holds21_15 0 2055 (by decide +kernel)))

theorem holds20_15 : Block.ok 16 data20_15 :=
  Block.pass (b := (Block.add (Block.part data21_13 2308 1683) (Block.part data21_14 0 2177))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_13 2308 1683 (by decide +kernel)) (Block.ok.part holds21_14 0 2177 (by decide +kernel)))

theorem holds20_14 : Block.ok 16 data20_14 :=
  Block.pass (b := (Block.add (Block.part data21_12 2753 1237) (Block.part data21_13 0 2308))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_12 2753 1237 (by decide +kernel)) (Block.ok.part holds21_13 0 2308 (by decide +kernel)))

theorem holds20_13 : Block.ok 16 data20_13 :=
  Block.pass (b := (Block.add (Block.part data21_11 3235 756) (Block.part data21_12 0 2753))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_11 3235 756 (by decide +kernel)) (Block.ok.part holds21_12 0 2753 (by decide +kernel)))

theorem holds20_12 : Block.ok 16 data20_12 :=
  Block.pass (b := (Block.add (Block.part data21_10 3601 389) (Block.part data21_11 0 3235))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_10 3601 389 (by decide +kernel)) (Block.ok.part holds21_11 0 3235 (by decide +kernel)))

theorem holds20_11 : Block.ok 16 data20_11 :=
  Block.pass (b := (Block.add (Block.part data21_9 3940 51) (Block.part data21_10 0 3601))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_9 3940 51 (by decide +kernel)) (Block.ok.part holds21_10 0 3601 (by decide +kernel)))

theorem holds20_10 : Block.ok 16 data20_10 :=
  Block.pass (b := (Block.part data21_9 148 3792)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_9 148 3792 (by decide +kernel))

theorem holds20_9 : Block.ok 16 data20_9 :=
  Block.pass (b := (Block.add (Block.part data21_8 411 3579) (Block.part data21_9 0 148))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_8 411 3579 (by decide +kernel)) (Block.ok.part holds21_9 0 148 (by decide +kernel)))

theorem holds20_8 : Block.ok 16 data20_8 :=
  Block.pass (b := (Block.add (Block.part data21_7 782 3209) (Block.part data21_8 0 411))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_7 782 3209 (by decide +kernel)) (Block.ok.part holds21_8 0 411 (by decide +kernel)))

theorem holds20_7 : Block.ok 16 data20_7 :=
  Block.pass (b := (Block.add (Block.part data21_6 1054 2936) (Block.part data21_7 0 782))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_6 1054 2936 (by decide +kernel)) (Block.ok.part holds21_7 0 782 (by decide +kernel)))

theorem holds20_6 : Block.ok 16 data20_6 :=
  Block.pass (b := (Block.add (Block.part data21_5 1239 2752) (Block.part data21_6 0 1054))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_5 1239 2752 (by decide +kernel)) (Block.ok.part holds21_6 0 1054 (by decide +kernel)))

theorem holds20_5 : Block.ok 16 data20_5 :=
  Block.pass (b := (Block.add (Block.part data21_4 1611 2379) (Block.part data21_5 0 1239))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_4 1611 2379 (by decide +kernel)) (Block.ok.part holds21_5 0 1239 (by decide +kernel)))

theorem holds20_4 : Block.ok 16 data20_4 :=
  Block.pass (b := (Block.add (Block.part data21_3 1956 2035) (Block.part data21_4 0 1611))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_3 1956 2035 (by decide +kernel)) (Block.ok.part holds21_4 0 1611 (by decide +kernel)))

theorem holds20_3 : Block.ok 16 data20_3 :=
  Block.pass (b := (Block.add (Block.part data21_2 2281 1709) (Block.part data21_3 0 1956))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_2 2281 1709 (by decide +kernel)) (Block.ok.part holds21_3 0 1956 (by decide +kernel)))

theorem holds20_2 : Block.ok 16 data20_2 :=
  Block.pass (b := (Block.add (Block.part data21_1 2797 1194) (Block.part data21_2 0 2281))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_1 2797 1194 (by decide +kernel)) (Block.ok.part holds21_2 0 2281 (by decide +kernel)))

theorem holds20_1 : Block.ok 16 data20_1 :=
  Block.pass (b := (Block.add (Block.part data21_0 3375 615) (Block.part data21_1 0 2797))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds21_0 3375 615 (by decide +kernel)) (Block.ok.part holds21_1 0 2797 (by decide +kernel)))

theorem holds20_0 : Block.ok 16 data20_0 :=
  Block.pass (b := (Block.part data21_0 0 3375)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds21_0 0 3375 (by decide +kernel))

theorem holds19_82 : Block.ok 16 data19_82 :=
  Block.pass (b := (Block.part data20_84 142 3873)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds20_84 142 3873 (by decide +kernel))

theorem holds19_81 : Block.ok 16 data19_81 :=
  Block.pass (b := (Block.add (Block.part data20_83 262 3752) (Block.part data20_84 0 142))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_83 262 3752 (by decide +kernel)) (Block.ok.part holds20_84 0 142 (by decide +kernel)))

theorem holds19_80 : Block.ok 16 data19_80 :=
  Block.pass (b := (Block.add (Block.part data20_82 399 3616) (Block.part data20_83 0 262))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_82 399 3616 (by decide +kernel)) (Block.ok.part holds20_83 0 262 (by decide +kernel)))

theorem holds19_79 : Block.ok 16 data19_79 :=
  Block.pass (b := (Block.add (Block.part data20_81 462 3552) (Block.part data20_82 0 399))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_81 462 3552 (by decide +kernel)) (Block.ok.part holds20_82 0 399 (by decide +kernel)))

theorem holds19_78 : Block.ok 16 data19_78 :=
  Block.pass (b := (Block.add (Block.part data20_80 507 3507) (Block.part data20_81 0 462))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_80 507 3507 (by decide +kernel)) (Block.ok.part holds20_81 0 462 (by decide +kernel)))

theorem holds19_77 : Block.ok 16 data19_77 :=
  Block.pass (b := (Block.add (Block.part data20_79 571 3444) (Block.part data20_80 0 507))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_79 571 3444 (by decide +kernel)) (Block.ok.part holds20_80 0 507 (by decide +kernel)))

theorem holds19_76 : Block.ok 16 data19_76 :=
  Block.pass (b := (Block.add (Block.part data20_78 713 3301) (Block.part data20_79 0 571))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds20_78 713 3301 (by decide +kernel)) (Block.ok.part holds20_79 0 571 (by decide +kernel)))
