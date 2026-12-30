module

public import PeakReview.Proofs.Edge16S101S004.Part00027

/-! Terminal root 16. The kernel checks every transition on 139,292 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S101S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds2_7 : Block.ok 16 data2_7 :=
  Block.pass (b := (Block.add (Block.part data3_7 3757 67) (Block.add data3_8 (Block.part data3_9 0 427)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_7 3757 67 (by decide +kernel)) (Block.ok.add holds3_8 (Block.ok.part holds3_9 0 427 (by decide +kernel))))

theorem holds2_6 : Block.ok 16 data2_6 :=
  Block.pass (b := (Block.add (Block.part data3_6 3205 618) (Block.part data3_7 0 3757))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_6 3205 618 (by decide +kernel)) (Block.ok.part holds3_7 0 3757 (by decide +kernel)))

theorem holds2_5 : Block.ok 16 data2_5 :=
  Block.pass (b := (Block.add (Block.part data3_5 2669 1154) (Block.part data3_6 0 3205))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_5 2669 1154 (by decide +kernel)) (Block.ok.part holds3_6 0 3205 (by decide +kernel)))

theorem holds2_4 : Block.ok 16 data2_4 :=
  Block.pass (b := (Block.add (Block.part data3_4 2026 1797) (Block.part data3_5 0 2669))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_4 2026 1797 (by decide +kernel)) (Block.ok.part holds3_5 0 2669 (by decide +kernel)))

theorem holds2_3 : Block.ok 16 data2_3 :=
  Block.pass (b := (Block.add (Block.part data3_3 1496 2328) (Block.part data3_4 0 2026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_3 1496 2328 (by decide +kernel)) (Block.ok.part holds3_4 0 2026 (by decide +kernel)))

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.add (Block.part data3_2 993 2830) (Block.part data3_3 0 1496))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_2 993 2830 (by decide +kernel)) (Block.ok.part holds3_3 0 1496 (by decide +kernel)))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.add (Block.part data3_1 439 3384) (Block.part data3_2 0 993))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds3_1 439 3384 (by decide +kernel)) (Block.ok.part holds3_2 0 993 (by decide +kernel)))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.add data3_0 (Block.part data3_1 0 439))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds3_0 (Block.ok.part holds3_1 0 439 (by decide +kernel)))

theorem holds1_13 : Block.ok 16 data1_13 :=
  Block.pass (b := (Block.add (Block.part data2_12 3918 9) data2_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_12 3918 9 (by decide +kernel)) holds2_13)

theorem holds1_12 : Block.ok 16 data1_12 :=
  Block.pass (b := (Block.part data2_12 170 3748)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_12 170 3748 (by decide +kernel))

theorem holds1_11 : Block.ok 16 data1_11 :=
  Block.pass (b := (Block.add (Block.part data2_11 215 3712) (Block.part data2_12 0 170))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_11 215 3712 (by decide +kernel)) (Block.ok.part holds2_12 0 170 (by decide +kernel)))

theorem holds1_10 : Block.ok 16 data1_10 :=
  Block.pass (b := (Block.add (Block.part data2_10 253 3674) (Block.part data2_11 0 215))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_10 253 3674 (by decide +kernel)) (Block.ok.part holds2_11 0 215 (by decide +kernel)))

theorem holds1_9 : Block.ok 16 data1_9 :=
  Block.pass (b := (Block.add (Block.part data2_9 309 3618) (Block.part data2_10 0 253))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_9 309 3618 (by decide +kernel)) (Block.ok.part holds2_10 0 253 (by decide +kernel)))

theorem holds1_8 : Block.ok 16 data1_8 :=
  Block.pass (b := (Block.add (Block.part data2_8 357 3570) (Block.part data2_9 0 309))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_8 357 3570 (by decide +kernel)) (Block.ok.part holds2_9 0 309 (by decide +kernel)))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.add (Block.part data2_7 418 3509) (Block.part data2_8 0 357))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_7 418 3509 (by decide +kernel)) (Block.ok.part holds2_8 0 357 (by decide +kernel)))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.add (Block.part data2_6 328 3599) (Block.part data2_7 0 418))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_6 328 3599 (by decide +kernel)) (Block.ok.part holds2_7 0 418 (by decide +kernel)))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.add (Block.part data2_5 146 3781) (Block.part data2_6 0 328))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_5 146 3781 (by decide +kernel)) (Block.ok.part holds2_6 0 328 (by decide +kernel)))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_3 3793 134) (Block.add data2_4 (Block.part data2_5 0 146)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_3 3793 134 (by decide +kernel)) (Block.ok.add holds2_4 (Block.ok.part holds2_5 0 146 (by decide +kernel))))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.add (Block.part data2_2 3670 257) (Block.part data2_3 0 3793))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_2 3670 257 (by decide +kernel)) (Block.ok.part holds2_3 0 3793 (by decide +kernel)))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_1 3760 167) (Block.part data2_2 0 3670))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 3760 167 (by decide +kernel)) (Block.ok.part holds2_2 0 3670 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.add (Block.part data2_0 3922 5) (Block.part data2_1 0 3760))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 3922 5 (by decide +kernel)) (Block.ok.part holds2_1 0 3760 (by decide +kernel)))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 3922)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 3922 (by decide +kernel))

theorem holds0_12 : Block.ok 16 data0_12 :=
  Block.pass (b := (Block.add (Block.part data1_12 3735 284) data1_13)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_12 3735 284 (by decide +kernel)) holds1_13)

theorem holds0_11 : Block.ok 16 data0_11 :=
  Block.pass (b := (Block.add (Block.part data1_11 3525 494) (Block.part data1_12 0 3735))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_11 3525 494 (by decide +kernel)) (Block.ok.part holds1_12 0 3735 (by decide +kernel)))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.add (Block.part data1_10 3151 868) (Block.part data1_11 0 3525))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_10 3151 868 (by decide +kernel)) (Block.ok.part holds1_11 0 3525 (by decide +kernel)))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_9 2884 1135) (Block.part data1_10 0 3151))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_9 2884 1135 (by decide +kernel)) (Block.ok.part holds1_10 0 3151 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_8 2596 1423) (Block.part data1_9 0 2884))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_8 2596 1423 (by decide +kernel)) (Block.ok.part holds1_9 0 2884 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.add (Block.part data1_7 2288 1731) (Block.part data1_8 0 2596))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_7 2288 1731 (by decide +kernel)) (Block.ok.part holds1_8 0 2596 (by decide +kernel)))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_6 1953 2066) (Block.part data1_7 0 2288))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 1953 2066 (by decide +kernel)) (Block.ok.part holds1_7 0 2288 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_5 1602 2417) (Block.part data1_6 0 1953))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 1602 2417 (by decide +kernel)) (Block.ok.part holds1_6 0 1953 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.add (Block.part data1_4 1247 2772) (Block.part data1_5 0 1602))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1247 2772 (by decide +kernel)) (Block.ok.part holds1_5 0 1602 (by decide +kernel)))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_3 904 3115) (Block.part data1_4 0 1247))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 904 3115 (by decide +kernel)) (Block.ok.part holds1_4 0 1247 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_2 573 3446) (Block.part data1_3 0 904))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 573 3446 (by decide +kernel)) (Block.ok.part holds1_3 0 904 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_1 290 3729) (Block.part data1_2 0 573))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 290 3729 (by decide +kernel)) (Block.ok.part holds1_2 0 573 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.add data1_0 (Block.part data1_1 0 290))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds1_0 (Block.ok.part holds1_1 0 290 (by decide +kernel)))
