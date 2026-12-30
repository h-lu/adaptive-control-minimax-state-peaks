module

public import PeakReview.Proofs.Edge16S101.Part00086

/-! Terminal root 16. The kernel checks every transition on 161,672 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds11_10 : Block.ok 16 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_12 1324 2514) (Block.part data12_13 0 1890))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 1324 2514 (by decide +kernel)) (Block.ok.part holds12_13 0 1890 (by decide +kernel)))

theorem holds11_9 : Block.ok 16 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_11 582 3256) (Block.part data12_12 0 1324))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 582 3256 (by decide +kernel)) (Block.ok.part holds12_12 0 1324 (by decide +kernel)))

theorem holds11_8 : Block.ok 16 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_9 3754 83) (Block.add data12_10 (Block.part data12_11 0 582)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 3754 83 (by decide +kernel)) (Block.ok.add holds12_10 (Block.ok.part holds12_11 0 582 (by decide +kernel))))

theorem holds11_7 : Block.ok 16 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_8 3073 765) (Block.part data12_9 0 3754))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 3073 765 (by decide +kernel)) (Block.ok.part holds12_9 0 3754 (by decide +kernel)))

theorem holds11_6 : Block.ok 16 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_7 2335 1503) (Block.part data12_8 0 3073))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 2335 1503 (by decide +kernel)) (Block.ok.part holds12_8 0 3073 (by decide +kernel)))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_6 1544 2294) (Block.part data12_7 0 2335))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 1544 2294 (by decide +kernel)) (Block.ok.part holds12_7 0 2335 (by decide +kernel)))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_5 631 3207) (Block.part data12_6 0 1544))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_5 631 3207 (by decide +kernel)) (Block.ok.part holds12_6 0 1544 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 3448 390) (Block.add data12_4 (Block.part data12_5 0 631)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 3448 390 (by decide +kernel)) (Block.ok.add holds12_4 (Block.ok.part holds12_5 0 631 (by decide +kernel))))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 2224 1614) (Block.part data12_3 0 3448))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 2224 1614 (by decide +kernel)) (Block.ok.part holds12_3 0 3448 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 1111 2727) (Block.part data12_2 0 2224))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 1111 2727 (by decide +kernel)) (Block.ok.part holds12_2 0 2224 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 1111))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 1111 (by decide +kernel)))

theorem holds10_11 : Block.ok 16 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_14 3228 707) data11_15)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 3228 707 (by decide +kernel)) holds11_15)

theorem holds10_10 : Block.ok 16 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_13 2311 1625) (Block.part data11_14 0 3228))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 2311 1625 (by decide +kernel)) (Block.ok.part holds11_14 0 3228 (by decide +kernel)))

theorem holds10_9 : Block.ok 16 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_12 1180 2755) (Block.part data11_13 0 2311))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 1180 2755 (by decide +kernel)) (Block.ok.part holds11_13 0 2311 (by decide +kernel)))

theorem holds10_8 : Block.ok 16 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_10 3791 144) (Block.add data11_11 (Block.part data11_12 0 1180)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 3791 144 (by decide +kernel)) (Block.ok.add holds11_11 (Block.ok.part holds11_12 0 1180 (by decide +kernel))))

theorem holds10_7 : Block.ok 16 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_9 2395 1541) (Block.part data11_10 0 3791))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 2395 1541 (by decide +kernel)) (Block.ok.part holds11_10 0 3791 (by decide +kernel)))

theorem holds10_6 : Block.ok 16 data10_6 :=
  Block.pass (b := (Block.add (Block.part data11_8 860 3075) (Block.part data11_9 0 2395))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 860 3075 (by decide +kernel)) (Block.ok.part holds11_9 0 2395 (by decide +kernel)))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_6 3325 611) (Block.add data11_7 (Block.part data11_8 0 860)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3325 611 (by decide +kernel)) (Block.ok.add holds11_7 (Block.ok.part holds11_8 0 860 (by decide +kernel))))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_5 1888 2047) (Block.part data11_6 0 3325))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 1888 2047 (by decide +kernel)) (Block.ok.part holds11_6 0 3325 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_4 426 3510) (Block.part data11_5 0 1888))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 426 3510 (by decide +kernel)) (Block.ok.part holds11_5 0 1888 (by decide +kernel)))

theorem holds10_2 : Block.ok 16 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 2828 1108) (Block.add data11_3 (Block.part data11_4 0 426)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 2828 1108 (by decide +kernel)) (Block.ok.add holds11_3 (Block.ok.part holds11_4 0 426 (by decide +kernel))))

theorem holds10_1 : Block.ok 16 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 1464 2471) (Block.part data11_2 0 2828))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 1464 2471 (by decide +kernel)) (Block.ok.part holds11_2 0 2828 (by decide +kernel)))

theorem holds10_0 : Block.ok 16 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 1464))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 1464 (by decide +kernel)))

theorem holds9_8 : Block.ok 16 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_10 3179 846) data10_11)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 3179 846 (by decide +kernel)) holds10_11)

theorem holds9_7 : Block.ok 16 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_9 2027 1998) (Block.part data10_10 0 3179))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 2027 1998 (by decide +kernel)) (Block.ok.part holds10_10 0 3179 (by decide +kernel)))

theorem holds9_6 : Block.ok 16 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_8 676 3349) (Block.part data10_9 0 2027))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 676 3349 (by decide +kernel)) (Block.ok.part holds10_9 0 2027 (by decide +kernel)))

theorem holds9_5 : Block.ok 16 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_6 3209 816) (Block.add data10_7 (Block.part data10_8 0 676)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3209 816 (by decide +kernel)) (Block.ok.add holds10_7 (Block.ok.part holds10_8 0 676 (by decide +kernel))))

theorem holds9_4 : Block.ok 16 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_5 1752 2273) (Block.part data10_6 0 3209))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1752 2273 (by decide +kernel)) (Block.ok.part holds10_6 0 3209 (by decide +kernel)))

theorem holds9_3 : Block.ok 16 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_4 250 3775) (Block.part data10_5 0 1752))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 250 3775 (by decide +kernel)) (Block.ok.part holds10_5 0 1752 (by decide +kernel)))

theorem holds9_2 : Block.ok 16 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 2773 1252) (Block.add data10_3 (Block.part data10_4 0 250)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 2773 1252 (by decide +kernel)) (Block.ok.add holds10_3 (Block.ok.part holds10_4 0 250 (by decide +kernel))))

theorem holds9_1 : Block.ok 16 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 1419 2606) (Block.part data10_2 0 2773))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 1419 2606 (by decide +kernel)) (Block.ok.part holds10_2 0 2773 (by decide +kernel)))

theorem holds9_0 : Block.ok 16 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 1419))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 1419 (by decide +kernel)))

theorem holds8_5 : Block.ok 16 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_7 2104 1556) data9_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_7 2104 1556 (by decide +kernel)) holds9_8)

theorem holds8_4 : Block.ok 16 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_6 260 3400) (Block.part data9_7 0 2104))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 260 3400 (by decide +kernel)) (Block.ok.part holds9_7 0 2104 (by decide +kernel)))

theorem holds8_3 : Block.ok 16 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_4 2123 1537) (Block.add data9_5 (Block.part data9_6 0 260)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2123 1537 (by decide +kernel)) (Block.ok.add holds9_5 (Block.ok.part holds9_6 0 260 (by decide +kernel))))

theorem holds8_2 : Block.ok 16 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_3 126 3534) (Block.part data9_4 0 2123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 126 3534 (by decide +kernel)) (Block.ok.part holds9_4 0 2123 (by decide +kernel)))

theorem holds8_1 : Block.ok 16 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 1895 1765) (Block.add data9_2 (Block.part data9_3 0 126)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 1895 1765 (by decide +kernel)) (Block.ok.add holds9_2 (Block.ok.part holds9_3 0 126 (by decide +kernel))))

theorem holds8_0 : Block.ok 16 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 1895))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 1895 (by decide +kernel)))

theorem holds7_3 : Block.ok 16 data7_3 :=
  Block.pass (b := (Block.add (Block.part data8_4 2019 1504) data8_5)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_4 2019 1504 (by decide +kernel)) holds8_5)

theorem holds7_2 : Block.ok 16 data7_2 :=
  Block.pass (b := (Block.add (Block.part data8_3 149 3374) (Block.part data8_4 0 2019))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_3 149 3374 (by decide +kernel)) (Block.ok.part holds8_4 0 2019 (by decide +kernel)))

theorem holds7_1 : Block.ok 16 data7_1 :=
  Block.pass (b := (Block.add (Block.part data8_1 1802 1721) (Block.add data8_2 (Block.part data8_3 0 149)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_1 1802 1721 (by decide +kernel)) (Block.ok.add holds8_2 (Block.ok.part holds8_3 0 149 (by decide +kernel))))

theorem holds7_0 : Block.ok 16 data7_0 :=
  Block.pass (b := (Block.add data8_0 (Block.part data8_1 0 1802))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds8_0 (Block.ok.part holds8_1 0 1802 (by decide +kernel)))

theorem holds6_2 : Block.ok 16 data6_2 :=
  Block.pass (b := (Block.add (Block.part data7_2 2496 807) data7_3)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds7_2 2496 807 (by decide +kernel)) holds7_3)
