module

public import PeakReview.Proofs.Edge20S005.Part00048

/-! Terminal root 20. The kernel checks every transition on 162,359 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S005
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.part data11_6 205 3671)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_6 205 3671 (by decide +kernel))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_5 546 3483) (Block.part data11_6 0 205))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 546 3483 (by decide +kernel)) (Block.ok.part holds11_6 0 205 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 683 3346) (Block.part data11_5 0 546))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 683 3346 (by decide +kernel)) (Block.ok.part holds11_5 0 546 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 650 3379) (Block.part data11_4 0 683))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 650 3379 (by decide +kernel)) (Block.ok.part holds11_4 0 683 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 567 3462) (Block.part data11_3 0 650))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 567 3462 (by decide +kernel)) (Block.ok.part holds11_3 0 650 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 316 3713) (Block.part data11_2 0 567))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 316 3713 (by decide +kernel)) (Block.ok.part holds11_2 0 567 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 316))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 316 (by decide +kernel)))

theorem holds9_16 : Block.ok 20 data9_16 :=
  Block.pass (b := (Block.part data10_16 215 3744)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_16 215 3744 (by decide +kernel))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_15 420 3539) (Block.part data10_16 0 215))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 420 3539 (by decide +kernel)) (Block.ok.part holds10_16 0 215 (by decide +kernel)))

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_14 576 3382) (Block.part data10_15 0 420))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 576 3382 (by decide +kernel)) (Block.ok.part holds10_15 0 420 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_13 748 3211) (Block.part data10_14 0 576))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 748 3211 (by decide +kernel)) (Block.ok.part holds10_14 0 576 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_12 947 3011) (Block.part data10_13 0 748))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 947 3011 (by decide +kernel)) (Block.ok.part holds10_13 0 748 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_11 1036 2923) (Block.part data10_12 0 947))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 1036 2923 (by decide +kernel)) (Block.ok.part holds10_12 0 947 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_10 1027 2932) (Block.part data10_11 0 1036))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 1027 2932 (by decide +kernel)) (Block.ok.part holds10_11 0 1036 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_9 1029 2929) (Block.part data10_10 0 1027))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 1029 2929 (by decide +kernel)) (Block.ok.part holds10_10 0 1027 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_8 979 2980) (Block.part data10_9 0 1029))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 979 2980 (by decide +kernel)) (Block.ok.part holds10_9 0 1029 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_7 1058 2900) (Block.part data10_8 0 979))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 1058 2900 (by decide +kernel)) (Block.ok.part holds10_8 0 979 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 1108 2851) (Block.part data10_7 0 1058))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 1108 2851 (by decide +kernel)) (Block.ok.part holds10_7 0 1058 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 1219 2740) (Block.part data10_6 0 1108))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1219 2740 (by decide +kernel)) (Block.ok.part holds10_6 0 1108 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 1093 2865) (Block.part data10_5 0 1219))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 1093 2865 (by decide +kernel)) (Block.ok.part holds10_5 0 1219 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 886 3073) (Block.part data10_4 0 1093))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 886 3073 (by decide +kernel)) (Block.ok.part holds10_4 0 1093 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 650 3308) (Block.part data10_3 0 886))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 650 3308 (by decide +kernel)) (Block.ok.part holds10_3 0 886 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 313 3646) (Block.part data10_2 0 650))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 313 3646 (by decide +kernel)) (Block.ok.part holds10_2 0 650 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 313))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 313 (by decide +kernel)))

theorem holds8_13 : Block.ok 20 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_15 3250 574) data9_16)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 3250 574 (by decide +kernel)) holds9_16)

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_14 2588 1236) (Block.part data9_15 0 3250))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 2588 1236 (by decide +kernel)) (Block.ok.part holds9_15 0 3250 (by decide +kernel)))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_13 1968 1856) (Block.part data9_14 0 2588))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 1968 1856 (by decide +kernel)) (Block.ok.part holds9_14 0 2588 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_12 1302 2522) (Block.part data9_13 0 1968))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 1302 2522 (by decide +kernel)) (Block.ok.part holds9_13 0 1968 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_11 499 3325) (Block.part data9_12 0 1302))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 499 3325 (by decide +kernel)) (Block.ok.part holds9_12 0 1302 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_9 3523 301) (Block.add data9_10 (Block.part data9_11 0 499)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 3523 301 (by decide +kernel)) (Block.ok.add holds9_10 (Block.ok.part holds9_11 0 499 (by decide +kernel))))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_8 2683 1140) (Block.part data9_9 0 3523))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 2683 1140 (by decide +kernel)) (Block.ok.part holds9_9 0 3523 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_7 1813 2011) (Block.part data9_8 0 2683))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 1813 2011 (by decide +kernel)) (Block.ok.part holds9_8 0 2683 (by decide +kernel)))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_6 1076 2748) (Block.part data9_7 0 1813))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 1076 2748 (by decide +kernel)) (Block.ok.part holds9_7 0 1813 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_5 134 3690) (Block.part data9_6 0 1076))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 134 3690 (by decide +kernel)) (Block.ok.part holds9_6 0 1076 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 2988 836) (Block.add data9_4 (Block.part data9_5 0 134)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 2988 836 (by decide +kernel)) (Block.ok.add holds9_4 (Block.ok.part holds9_5 0 134 (by decide +kernel))))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 2043 1781) (Block.part data9_3 0 2988))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2043 1781 (by decide +kernel)) (Block.ok.part holds9_3 0 2988 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 1069 2755) (Block.part data9_2 0 2043))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1069 2755 (by decide +kernel)) (Block.ok.part holds9_2 0 2043 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 1069))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 1069 (by decide +kernel)))

theorem holds7_10 : Block.ok 20 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_12 3105 812) data8_13)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 3105 812 (by decide +kernel)) holds8_13)

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_11 2241 1676) (Block.part data8_12 0 3105))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 2241 1676 (by decide +kernel)) (Block.ok.part holds8_12 0 3105 (by decide +kernel)))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_10 1427 2490) (Block.part data8_11 0 2241))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 1427 2490 (by decide +kernel)) (Block.ok.part holds8_11 0 2241 (by decide +kernel)))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_9 383 3534) (Block.part data8_10 0 1427))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 383 3534 (by decide +kernel)) (Block.ok.part holds8_10 0 1427 (by decide +kernel)))
