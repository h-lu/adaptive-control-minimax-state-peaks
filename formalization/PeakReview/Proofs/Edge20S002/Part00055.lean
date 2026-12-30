module

public import PeakReview.Proofs.Edge20S002.Part00048

/-! Terminal root 20. The kernel checks every transition on 165,352 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S002
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_12 1881 1988) (Block.part data11_13 0 1598))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 1881 1988 (by decide +kernel)) (Block.ok.part holds11_13 0 1598 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_11 2163 1705) (Block.part data11_12 0 1881))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 2163 1705 (by decide +kernel)) (Block.ok.part holds11_12 0 1881 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_10 2548 1321) (Block.part data11_11 0 2163))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_10 2548 1321 (by decide +kernel)) (Block.ok.part holds11_11 0 2163 (by decide +kernel)))

theorem holds10_10 : Block.ok 20 data10_10 :=
  Block.pass (b := (Block.add (Block.part data11_9 2903 965) (Block.part data11_10 0 2548))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_9 2903 965 (by decide +kernel)) (Block.ok.part holds11_10 0 2548 (by decide +kernel)))

theorem holds10_9 : Block.ok 20 data10_9 :=
  Block.pass (b := (Block.add (Block.part data11_8 3113 756) (Block.part data11_9 0 2903))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_8 3113 756 (by decide +kernel)) (Block.ok.part holds11_9 0 2903 (by decide +kernel)))

theorem holds10_8 : Block.ok 20 data10_8 :=
  Block.pass (b := (Block.add (Block.part data11_7 3430 438) (Block.part data11_8 0 3113))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_7 3430 438 (by decide +kernel)) (Block.ok.part holds11_8 0 3113 (by decide +kernel)))

theorem holds10_7 : Block.ok 20 data10_7 :=
  Block.pass (b := (Block.add (Block.part data11_6 3840 29) (Block.part data11_7 0 3430))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_6 3840 29 (by decide +kernel)) (Block.ok.part holds11_7 0 3430 (by decide +kernel)))

theorem holds10_6 : Block.ok 20 data10_6 :=
  Block.pass (b := (Block.part data11_6 309 3531)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_6 309 3531 (by decide +kernel))

theorem holds10_5 : Block.ok 20 data10_5 :=
  Block.pass (b := (Block.add (Block.part data11_5 525 3344) (Block.part data11_6 0 309))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_5 525 3344 (by decide +kernel)) (Block.ok.part holds11_6 0 309 (by decide +kernel)))

theorem holds10_4 : Block.ok 20 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 468 3400) (Block.part data11_5 0 525))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 468 3400 (by decide +kernel)) (Block.ok.part holds11_5 0 525 (by decide +kernel)))

theorem holds10_3 : Block.ok 20 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 450 3419) (Block.part data11_4 0 468))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 450 3419 (by decide +kernel)) (Block.ok.part holds11_4 0 468 (by decide +kernel)))

theorem holds10_2 : Block.ok 20 data10_2 :=
  Block.pass (b := (Block.add (Block.part data11_2 312 3556) (Block.part data11_3 0 450))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_2 312 3556 (by decide +kernel)) (Block.ok.part holds11_3 0 450 (by decide +kernel)))

theorem holds10_1 : Block.ok 20 data10_1 :=
  Block.pass (b := (Block.add (Block.part data11_1 143 3726) (Block.part data11_2 0 312))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_1 143 3726 (by decide +kernel)) (Block.ok.part holds11_2 0 312 (by decide +kernel)))

theorem holds10_0 : Block.ok 20 data10_0 :=
  Block.pass (b := (Block.add data11_0 (Block.part data11_1 0 143))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds11_0 (Block.ok.part holds11_1 0 143 (by decide +kernel)))

theorem holds9_18 : Block.ok 20 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_18 3685 191) data10_19)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_18 3685 191 (by decide +kernel)) holds10_19)

theorem holds9_17 : Block.ok 20 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_17 3466 409) (Block.part data10_18 0 3685))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_17 3466 409 (by decide +kernel)) (Block.ok.part holds10_18 0 3685 (by decide +kernel)))

theorem holds9_16 : Block.ok 20 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_16 3369 507) (Block.part data10_17 0 3466))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_16 3369 507 (by decide +kernel)) (Block.ok.part holds10_17 0 3466 (by decide +kernel)))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_15 3135 740) (Block.part data10_16 0 3369))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 3135 740 (by decide +kernel)) (Block.ok.part holds10_16 0 3369 (by decide +kernel)))

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_14 2806 1070) (Block.part data10_15 0 3135))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 2806 1070 (by decide +kernel)) (Block.ok.part holds10_15 0 3135 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_13 2591 1284) (Block.part data10_14 0 2806))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 2591 1284 (by decide +kernel)) (Block.ok.part holds10_14 0 2806 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_12 2443 1433) (Block.part data10_13 0 2591))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 2443 1433 (by decide +kernel)) (Block.ok.part holds10_13 0 2591 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_11 2299 1576) (Block.part data10_12 0 2443))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 2299 1576 (by decide +kernel)) (Block.ok.part holds10_12 0 2443 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_10 2218 1658) (Block.part data10_11 0 2299))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 2218 1658 (by decide +kernel)) (Block.ok.part holds10_11 0 2299 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_9 2007 1869) (Block.part data10_10 0 2218))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 2007 1869 (by decide +kernel)) (Block.ok.part holds10_10 0 2218 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_8 1736 2139) (Block.part data10_9 0 2007))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 1736 2139 (by decide +kernel)) (Block.ok.part holds10_9 0 2007 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_7 1517 2359) (Block.part data10_8 0 1736))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 1517 2359 (by decide +kernel)) (Block.ok.part holds10_8 0 1736 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_6 1416 2459) (Block.part data10_7 0 1517))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 1416 2459 (by decide +kernel)) (Block.ok.part holds10_7 0 1517 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_5 1264 2612) (Block.part data10_6 0 1416))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 1264 2612 (by decide +kernel)) (Block.ok.part holds10_6 0 1416 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_4 1010 2865) (Block.part data10_5 0 1264))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 1010 2865 (by decide +kernel)) (Block.ok.part holds10_5 0 1264 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_3 701 3175) (Block.part data10_4 0 1010))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 701 3175 (by decide +kernel)) (Block.ok.part holds10_4 0 1010 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_2 335 3540) (Block.part data10_3 0 701))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 335 3540 (by decide +kernel)) (Block.ok.part holds10_3 0 701 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_1 58 3818) (Block.part data10_2 0 335))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 58 3818 (by decide +kernel)) (Block.ok.part holds10_2 0 335 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.add data10_0 (Block.part data10_1 0 58))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds10_0 (Block.ok.part holds10_1 0 58 (by decide +kernel)))

theorem holds8_15 : Block.ok 20 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_17 3300 669) data9_18)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 3300 669 (by decide +kernel)) holds9_18)

theorem holds8_14 : Block.ok 20 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_16 2626 1343) (Block.part data9_17 0 3300))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 2626 1343 (by decide +kernel)) (Block.ok.part holds9_17 0 3300 (by decide +kernel)))

theorem holds8_13 : Block.ok 20 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_15 1906 2063) (Block.part data9_16 0 2626))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 1906 2063 (by decide +kernel)) (Block.ok.part holds9_16 0 2626 (by decide +kernel)))

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_14 1108 2862) (Block.part data9_15 0 1906))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 1108 2862 (by decide +kernel)) (Block.ok.part holds9_15 0 1906 (by decide +kernel)))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_13 397 3572) (Block.part data9_14 0 1108))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_13 397 3572 (by decide +kernel)) (Block.ok.part holds9_14 0 1108 (by decide +kernel)))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_11 3550 419) (Block.add data9_12 (Block.part data9_13 0 397)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 3550 419 (by decide +kernel)) (Block.ok.add holds9_12 (Block.ok.part holds9_13 0 397 (by decide +kernel))))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_10 2736 1233) (Block.part data9_11 0 3550))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 2736 1233 (by decide +kernel)) (Block.ok.part holds9_11 0 3550 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_9 1894 2076) (Block.part data9_10 0 2736))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 1894 2076 (by decide +kernel)) (Block.ok.part holds9_10 0 2736 (by decide +kernel)))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_8 1215 2754) (Block.part data9_9 0 1894))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 1215 2754 (by decide +kernel)) (Block.ok.part holds9_9 0 1894 (by decide +kernel)))
