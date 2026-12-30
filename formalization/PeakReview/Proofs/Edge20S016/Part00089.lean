module

public import PeakReview.Proofs.Edge20S016.Part00083

/-! Terminal root 20. The kernel checks every transition on 140,578 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 2577 1385) (Block.part data9_3 0 3889))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 2577 1385 (by decide +kernel)) (Block.ok.part holds9_3 0 3889 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 1319 2643) (Block.part data9_2 0 2577))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1319 2643 (by decide +kernel)) (Block.ok.part holds9_2 0 2577 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 1319))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 1319 (by decide +kernel)))

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_13 1974 1882) data8_14)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 1974 1882 (by decide +kernel)) holds8_14)

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_12 139 3717) (Block.part data8_13 0 1974))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_12 139 3717 (by decide +kernel)) (Block.ok.part holds8_13 0 1974 (by decide +kernel)))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_10 2124 1732) (Block.add data8_11 (Block.part data8_12 0 139)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 2124 1732 (by decide +kernel)) (Block.ok.add holds8_11 (Block.ok.part holds8_12 0 139 (by decide +kernel))))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_9 303 3553) (Block.part data8_10 0 2124))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 303 3553 (by decide +kernel)) (Block.ok.part holds8_10 0 2124 (by decide +kernel)))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_7 2293 1563) (Block.add data8_8 (Block.part data8_9 0 303)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 2293 1563 (by decide +kernel)) (Block.ok.add holds8_8 (Block.ok.part holds8_9 0 303 (by decide +kernel))))

theorem holds7_4 : Block.ok 20 data7_4 :=
  Block.pass (b := (Block.add (Block.part data8_6 448 3408) (Block.part data8_7 0 2293))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 448 3408 (by decide +kernel)) (Block.ok.part holds8_7 0 2293 (by decide +kernel)))

theorem holds7_3 : Block.ok 20 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_4 2328 1528) (Block.add data8_5 (Block.part data8_6 0 448)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2328 1528 (by decide +kernel)) (Block.ok.add holds8_5 (Block.ok.part holds8_6 0 448 (by decide +kernel))))

theorem holds7_2 : Block.ok 20 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_3 314 3542) (Block.part data8_4 0 2328))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 314 3542 (by decide +kernel)) (Block.ok.part holds8_4 0 2328 (by decide +kernel)))

theorem holds7_1 : Block.ok 20 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 2123 1733) (Block.add data8_2 (Block.part data8_3 0 314)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 2123 1733 (by decide +kernel)) (Block.ok.add holds8_2 (Block.ok.part holds8_3 0 314 (by decide +kernel))))

theorem holds7_0 : Block.ok 20 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 2123))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 2123 (by decide +kernel)))

theorem holds6_6 : Block.ok 20 data6_6 :=
  Block.pass (b := (Block.add (Block.part data7_8 2396 1631) data7_9)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_8 2396 1631 (by decide +kernel)) holds7_9)

theorem holds6_5 : Block.ok 20 data6_5 :=
  Block.pass (b := (Block.add (Block.part data7_7 770 3257) (Block.part data7_8 0 2396))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_7 770 3257 (by decide +kernel)) (Block.ok.part holds7_8 0 2396 (by decide +kernel)))

theorem holds6_4 : Block.ok 20 data6_4 :=
  Block.pass (b := (Block.add (Block.part data7_5 3054 973) (Block.add data7_6 (Block.part data7_7 0 770)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_5 3054 973 (by decide +kernel)) (Block.ok.add holds7_6 (Block.ok.part holds7_7 0 770 (by decide +kernel))))

theorem holds6_3 : Block.ok 20 data6_3 :=
  Block.pass (b := (Block.add (Block.part data7_4 1378 2649) (Block.part data7_5 0 3054))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_4 1378 2649 (by decide +kernel)) (Block.ok.part holds7_5 0 3054 (by decide +kernel)))

theorem holds6_2 : Block.ok 20 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 3706 321) (Block.add data7_3 (Block.part data7_4 0 1378)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 3706 321 (by decide +kernel)) (Block.ok.add holds7_3 (Block.ok.part holds7_4 0 1378 (by decide +kernel))))

theorem holds6_1 : Block.ok 20 data6_1 :=
  Block.pass (b := (Block.add (Block.part data7_1 1872 2155) (Block.part data7_2 0 3706))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_1 1872 2155 (by decide +kernel)) (Block.ok.part holds7_2 0 3706 (by decide +kernel)))

theorem holds6_0 : Block.ok 20 data6_0 :=
  Block.pass (b := (Block.add data7_0 (Block.part data7_1 0 1872))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds7_0 (Block.ok.part holds7_1 0 1872 (by decide +kernel)))

theorem holds5_4 : Block.ok 20 data5_4 :=
  Block.pass (b := (Block.add (Block.part data6_5 2284 1420) data6_6)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_5 2284 1420 (by decide +kernel)) holds6_6)

theorem holds5_3 : Block.ok 20 data5_3 :=
  Block.pass (b := (Block.add (Block.part data6_4 844 2861) (Block.part data6_5 0 2284))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_4 844 2861 (by decide +kernel)) (Block.ok.part holds6_5 0 2284 (by decide +kernel)))

theorem holds5_2 : Block.ok 20 data5_2 :=
  Block.pass (b := (Block.add (Block.part data6_2 3147 558) (Block.add data6_3 (Block.part data6_4 0 844)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_2 3147 558 (by decide +kernel)) (Block.ok.add holds6_3 (Block.ok.part holds6_4 0 844 (by decide +kernel))))

theorem holds5_1 : Block.ok 20 data5_1 :=
  Block.pass (b := (Block.add (Block.part data6_1 1664 2040) (Block.part data6_2 0 3147))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds6_1 1664 2040 (by decide +kernel)) (Block.ok.part holds6_2 0 3147 (by decide +kernel)))

theorem holds5_0 : Block.ok 20 data5_0 :=
  Block.pass (b := (Block.add data6_0 (Block.part data6_1 0 1664))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds6_0 (Block.ok.part holds6_1 0 1664 (by decide +kernel)))

theorem holds4_3 : Block.ok 20 data4_3 :=
  Block.pass (b := (Block.add (Block.part data5_3 2696 671) data5_4)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_3 2696 671 (by decide +kernel)) holds5_4)

theorem holds4_2 : Block.ok 20 data4_2 :=
  Block.pass (b := (Block.add (Block.part data5_2 2011 1356) (Block.part data5_3 0 2696))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_2 2011 1356 (by decide +kernel)) (Block.ok.part holds5_3 0 2696 (by decide +kernel)))

theorem holds4_1 : Block.ok 20 data4_1 :=
  Block.pass (b := (Block.add (Block.part data5_1 1202 2165) (Block.part data5_2 0 2011))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds5_1 1202 2165 (by decide +kernel)) (Block.ok.part holds5_2 0 2011 (by decide +kernel)))

theorem holds4_0 : Block.ok 20 data4_0 :=
  Block.pass (b := (Block.add data5_0 (Block.part data5_1 0 1202))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds5_0 (Block.ok.part holds5_1 0 1202 (by decide +kernel)))

theorem holds3_2 : Block.ok 20 data3_2 :=
  Block.pass (b := (Block.add (Block.part data4_2 2329 817) data4_3)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_2 2329 817 (by decide +kernel)) holds4_3)

theorem holds3_1 : Block.ok 20 data3_1 :=
  Block.pass (b := (Block.add (Block.part data4_1 1397 1749) (Block.part data4_2 0 2329))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds4_1 1397 1749 (by decide +kernel)) (Block.ok.part holds4_2 0 2329 (by decide +kernel)))

theorem holds3_0 : Block.ok 20 data3_0 :=
  Block.pass (b := (Block.add data4_0 (Block.part data4_1 0 1397))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds4_0 (Block.ok.part holds4_1 0 1397 (by decide +kernel)))

theorem holds2_2 : Block.ok 20 data2_2 :=
  Block.pass (b := (Block.part data3_2 276 3415)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_2 276 3415 (by decide +kernel))

theorem holds2_1 : Block.ok 20 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 256 3435) (Block.part data3_2 0 276))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 256 3435 (by decide +kernel)) (Block.ok.part holds3_2 0 276 (by decide +kernel)))

theorem holds2_0 : Block.ok 20 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 256))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 256 (by decide +kernel)))

theorem holds1_1 : Block.ok 20 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_1 1790 1484) data2_2)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1790 1484 (by decide +kernel)) holds2_2)

theorem holds1_0 : Block.ok 20 data1_0 :=
  Block.pass (b := (Block.add data2_0 (Block.part data2_1 0 1790))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds2_0 (Block.ok.part holds2_1 0 1790 (by decide +kernel)))

theorem holds0_1 : Block.ok 20 data0_1 :=
  Block.pass (b := (Block.part data1_1 91 3665)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_1 91 3665 (by decide +kernel))

theorem holds0_0 : Block.ok 20 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 91))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 91 (by decide +kernel)))
