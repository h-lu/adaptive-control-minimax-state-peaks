module

public import PeakReview.Proofs.Edge20S001.Part00048

/-! Terminal root 20. The kernel checks every transition on 161,952 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S001
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds9_18 : Block.ok 20 data9_18 :=
  Block.pass (b := (Block.add (Block.part data10_17 3630 190) data10_18)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_17 3630 190 (by decide +kernel)) holds10_18)

theorem holds9_17 : Block.ok 20 data9_17 :=
  Block.pass (b := (Block.add (Block.part data10_16 3504 316) (Block.part data10_17 0 3630))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_16 3504 316 (by decide +kernel)) (Block.ok.part holds10_17 0 3630 (by decide +kernel)))

theorem holds9_16 : Block.ok 20 data9_16 :=
  Block.pass (b := (Block.add (Block.part data10_15 3381 439) (Block.part data10_16 0 3504))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_15 3381 439 (by decide +kernel)) (Block.ok.part holds10_16 0 3504 (by decide +kernel)))

theorem holds9_15 : Block.ok 20 data9_15 :=
  Block.pass (b := (Block.add (Block.part data10_14 3400 420) (Block.part data10_15 0 3381))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_14 3400 420 (by decide +kernel)) (Block.ok.part holds10_15 0 3381 (by decide +kernel)))

theorem holds9_14 : Block.ok 20 data9_14 :=
  Block.pass (b := (Block.add (Block.part data10_13 3256 564) (Block.part data10_14 0 3400))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_13 3256 564 (by decide +kernel)) (Block.ok.part holds10_14 0 3400 (by decide +kernel)))

theorem holds9_13 : Block.ok 20 data9_13 :=
  Block.pass (b := (Block.add (Block.part data10_12 3324 496) (Block.part data10_13 0 3256))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_12 3324 496 (by decide +kernel)) (Block.ok.part holds10_13 0 3256 (by decide +kernel)))

theorem holds9_12 : Block.ok 20 data9_12 :=
  Block.pass (b := (Block.add (Block.part data10_11 3272 548) (Block.part data10_12 0 3324))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_11 3272 548 (by decide +kernel)) (Block.ok.part holds10_12 0 3324 (by decide +kernel)))

theorem holds9_11 : Block.ok 20 data9_11 :=
  Block.pass (b := (Block.add (Block.part data10_10 3228 592) (Block.part data10_11 0 3272))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_10 3228 592 (by decide +kernel)) (Block.ok.part holds10_11 0 3272 (by decide +kernel)))

theorem holds9_10 : Block.ok 20 data9_10 :=
  Block.pass (b := (Block.add (Block.part data10_9 3149 671) (Block.part data10_10 0 3228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_9 3149 671 (by decide +kernel)) (Block.ok.part holds10_10 0 3228 (by decide +kernel)))

theorem holds9_9 : Block.ok 20 data9_9 :=
  Block.pass (b := (Block.add (Block.part data10_8 3164 656) (Block.part data10_9 0 3149))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_8 3164 656 (by decide +kernel)) (Block.ok.part holds10_9 0 3149 (by decide +kernel)))

theorem holds9_8 : Block.ok 20 data9_8 :=
  Block.pass (b := (Block.add (Block.part data10_7 3270 550) (Block.part data10_8 0 3164))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_7 3270 550 (by decide +kernel)) (Block.ok.part holds10_8 0 3164 (by decide +kernel)))

theorem holds9_7 : Block.ok 20 data9_7 :=
  Block.pass (b := (Block.add (Block.part data10_6 3274 546) (Block.part data10_7 0 3270))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_6 3274 546 (by decide +kernel)) (Block.ok.part holds10_7 0 3270 (by decide +kernel)))

theorem holds9_6 : Block.ok 20 data9_6 :=
  Block.pass (b := (Block.add (Block.part data10_5 3384 436) (Block.part data10_6 0 3274))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_5 3384 436 (by decide +kernel)) (Block.ok.part holds10_6 0 3274 (by decide +kernel)))

theorem holds9_5 : Block.ok 20 data9_5 :=
  Block.pass (b := (Block.add (Block.part data10_4 3435 385) (Block.part data10_5 0 3384))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_4 3435 385 (by decide +kernel)) (Block.ok.part holds10_5 0 3384 (by decide +kernel)))

theorem holds9_4 : Block.ok 20 data9_4 :=
  Block.pass (b := (Block.add (Block.part data10_3 3545 275) (Block.part data10_4 0 3435))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_3 3545 275 (by decide +kernel)) (Block.ok.part holds10_4 0 3435 (by decide +kernel)))

theorem holds9_3 : Block.ok 20 data9_3 :=
  Block.pass (b := (Block.add (Block.part data10_2 3493 327) (Block.part data10_3 0 3545))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_2 3493 327 (by decide +kernel)) (Block.ok.part holds10_3 0 3545 (by decide +kernel)))

theorem holds9_2 : Block.ok 20 data9_2 :=
  Block.pass (b := (Block.add (Block.part data10_1 3402 418) (Block.part data10_2 0 3493))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_1 3402 418 (by decide +kernel)) (Block.ok.part holds10_2 0 3493 (by decide +kernel)))

theorem holds9_1 : Block.ok 20 data9_1 :=
  Block.pass (b := (Block.add (Block.part data10_0 3408 412) (Block.part data10_1 0 3402))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds10_0 3408 412 (by decide +kernel)) (Block.ok.part holds10_1 0 3402 (by decide +kernel)))

theorem holds9_0 : Block.ok 20 data9_0 :=
  Block.pass (b := (Block.part data10_0 0 3408)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds10_0 0 3408 (by decide +kernel))

theorem holds8_15 : Block.ok 20 data8_15 :=
  Block.pass (b := (Block.add (Block.part data9_17 2825 1020) data9_18)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_17 2825 1020 (by decide +kernel)) holds9_18)

theorem holds8_14 : Block.ok 20 data8_14 :=
  Block.pass (b := (Block.add (Block.part data9_16 1809 2036) (Block.part data9_17 0 2825))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_16 1809 2036 (by decide +kernel)) (Block.ok.part holds9_17 0 2825 (by decide +kernel)))

theorem holds8_13 : Block.ok 20 data8_13 :=
  Block.pass (b := (Block.add (Block.part data9_15 896 2948) (Block.part data9_16 0 1809))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_15 896 2948 (by decide +kernel)) (Block.ok.part holds9_16 0 1809 (by decide +kernel)))

theorem holds8_12 : Block.ok 20 data8_12 :=
  Block.pass (b := (Block.add (Block.part data9_14 36 3809) (Block.part data9_15 0 896))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_14 36 3809 (by decide +kernel)) (Block.ok.part holds9_15 0 896 (by decide +kernel)))

theorem holds8_11 : Block.ok 20 data8_11 :=
  Block.pass (b := (Block.add (Block.part data9_12 3127 717) (Block.add data9_13 (Block.part data9_14 0 36)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_12 3127 717 (by decide +kernel)) (Block.ok.add holds9_13 (Block.ok.part holds9_14 0 36 (by decide +kernel))))

theorem holds8_10 : Block.ok 20 data8_10 :=
  Block.pass (b := (Block.add (Block.part data9_11 2382 1463) (Block.part data9_12 0 3127))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_11 2382 1463 (by decide +kernel)) (Block.ok.part holds9_12 0 3127 (by decide +kernel)))

theorem holds8_9 : Block.ok 20 data8_9 :=
  Block.pass (b := (Block.add (Block.part data9_10 1592 2253) (Block.part data9_11 0 2382))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_10 1592 2253 (by decide +kernel)) (Block.ok.part holds9_11 0 2382 (by decide +kernel)))

theorem holds8_8 : Block.ok 20 data8_8 :=
  Block.pass (b := (Block.add (Block.part data9_9 871 2973) (Block.part data9_10 0 1592))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_9 871 2973 (by decide +kernel)) (Block.ok.part holds9_10 0 1592 (by decide +kernel)))

theorem holds8_7 : Block.ok 20 data8_7 :=
  Block.pass (b := (Block.add (Block.part data9_8 239 3606) (Block.part data9_9 0 871))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_8 239 3606 (by decide +kernel)) (Block.ok.part holds9_9 0 871 (by decide +kernel)))

theorem holds8_6 : Block.ok 20 data8_6 :=
  Block.pass (b := (Block.add (Block.part data9_6 3439 405) (Block.add data9_7 (Block.part data9_8 0 239)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_6 3439 405 (by decide +kernel)) (Block.ok.add holds9_7 (Block.ok.part holds9_8 0 239 (by decide +kernel))))

theorem holds8_5 : Block.ok 20 data8_5 :=
  Block.pass (b := (Block.add (Block.part data9_5 2720 1125) (Block.part data9_6 0 3439))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_5 2720 1125 (by decide +kernel)) (Block.ok.part holds9_6 0 3439 (by decide +kernel)))

theorem holds8_4 : Block.ok 20 data8_4 :=
  Block.pass (b := (Block.add (Block.part data9_4 2085 1760) (Block.part data9_5 0 2720))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_4 2085 1760 (by decide +kernel)) (Block.ok.part holds9_5 0 2720 (by decide +kernel)))

theorem holds8_3 : Block.ok 20 data8_3 :=
  Block.pass (b := (Block.add (Block.part data9_3 1436 2408) (Block.part data9_4 0 2085))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_3 1436 2408 (by decide +kernel)) (Block.ok.part holds9_4 0 2085 (by decide +kernel)))

theorem holds8_2 : Block.ok 20 data8_2 :=
  Block.pass (b := (Block.add (Block.part data9_2 822 3023) (Block.part data9_3 0 1436))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_2 822 3023 (by decide +kernel)) (Block.ok.part holds9_3 0 1436 (by decide +kernel)))

theorem holds8_1 : Block.ok 20 data8_1 :=
  Block.pass (b := (Block.add (Block.part data9_1 348 3497) (Block.part data9_2 0 822))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds9_1 348 3497 (by decide +kernel)) (Block.ok.part holds9_2 0 822 (by decide +kernel)))

theorem holds8_0 : Block.ok 20 data8_0 :=
  Block.pass (b := (Block.add data9_0 (Block.part data9_1 0 348))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds9_0 (Block.ok.part holds9_1 0 348 (by decide +kernel)))

theorem holds7_11 : Block.ok 20 data7_11 :=
  Block.pass (b := (Block.add (Block.part data8_14 2333 1550) data8_15)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_14 2333 1550 (by decide +kernel)) holds8_15)

theorem holds7_10 : Block.ok 20 data7_10 :=
  Block.pass (b := (Block.add (Block.part data8_13 696 3187) (Block.part data8_14 0 2333))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_13 696 3187 (by decide +kernel)) (Block.ok.part holds8_14 0 2333 (by decide +kernel)))

theorem holds7_9 : Block.ok 20 data7_9 :=
  Block.pass (b := (Block.add (Block.part data8_11 3045 838) (Block.add data8_12 (Block.part data8_13 0 696)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_11 3045 838 (by decide +kernel)) (Block.ok.add holds8_12 (Block.ok.part holds8_13 0 696 (by decide +kernel))))

theorem holds7_8 : Block.ok 20 data7_8 :=
  Block.pass (b := (Block.add (Block.part data8_10 1831 2052) (Block.part data8_11 0 3045))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_10 1831 2052 (by decide +kernel)) (Block.ok.part holds8_11 0 3045 (by decide +kernel)))

theorem holds7_7 : Block.ok 20 data7_7 :=
  Block.pass (b := (Block.add (Block.part data8_9 628 3254) (Block.part data8_10 0 1831))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_9 628 3254 (by decide +kernel)) (Block.ok.part holds8_10 0 1831 (by decide +kernel)))

theorem holds7_6 : Block.ok 20 data7_6 :=
  Block.pass (b := (Block.add (Block.part data8_7 3202 681) (Block.add data8_8 (Block.part data8_9 0 628)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_7 3202 681 (by decide +kernel)) (Block.ok.add holds8_8 (Block.ok.part holds8_9 0 628 (by decide +kernel))))

theorem holds7_5 : Block.ok 20 data7_5 :=
  Block.pass (b := (Block.add (Block.part data8_6 2029 1853) (Block.part data8_7 0 3202))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds8_6 2029 1853 (by decide +kernel)) (Block.ok.part holds8_7 0 3202 (by decide +kernel)))
