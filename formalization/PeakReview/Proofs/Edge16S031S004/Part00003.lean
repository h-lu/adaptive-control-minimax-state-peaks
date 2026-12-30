module

public import PeakReview.Proofs.LanePressure
public import PeakReview.Proofs.Edge16S031S004.Data

/-! Terminal root 16. The kernel checks every transition on 80,488 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S031S004
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem domain : Mesh.Normal.middle 16 := .inr (by decide)

theorem holds3_0 : Block.ok 16 data3_0 :=
  Block.pass (b := Block.empty) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.empty_ok _)

theorem holds2_2 : Block.ok 16 data2_2 :=
  Block.pass (b := (Block.part data3_0 573 80)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 573 80 (by decide +kernel))

theorem holds2_1 : Block.ok 16 data2_1 :=
  Block.pass (b := (Block.part data3_0 361 212)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 361 212 (by decide +kernel))

theorem holds2_0 : Block.ok 16 data2_0 :=
  Block.pass (b := (Block.part data3_0 0 361)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds3_0 0 361 (by decide +kernel))

theorem holds1_7 : Block.ok 16 data1_7 :=
  Block.pass (b := (Block.part data2_2 1824 916)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 1824 916 (by decide +kernel))

theorem holds1_6 : Block.ok 16 data1_6 :=
  Block.pass (b := (Block.part data2_2 958 866)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 958 866 (by decide +kernel))

theorem holds1_5 : Block.ok 16 data1_5 :=
  Block.pass (b := (Block.part data2_2 80 878)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_2 80 878 (by decide +kernel))

theorem holds1_4 : Block.ok 16 data1_4 :=
  Block.pass (b := (Block.add (Block.part data2_1 1921 819) (Block.part data2_2 0 80))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_1 1921 819 (by decide +kernel)) (Block.ok.part holds2_2 0 80 (by decide +kernel)))

theorem holds1_3 : Block.ok 16 data1_3 :=
  Block.pass (b := (Block.part data2_1 758 1163)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_1 758 1163 (by decide +kernel))

theorem holds1_2 : Block.ok 16 data1_2 :=
  Block.pass (b := (Block.add (Block.part data2_0 2302 438) (Block.part data2_1 0 758))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds2_0 2302 438 (by decide +kernel)) (Block.ok.part holds2_1 0 758 (by decide +kernel)))

theorem holds1_1 : Block.ok 16 data1_1 :=
  Block.pass (b := (Block.part data2_0 1110 1192)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 1110 1192 (by decide +kernel))

theorem holds1_0 : Block.ok 16 data1_0 :=
  Block.pass (b := (Block.part data2_0 0 1110)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds2_0 0 1110 (by decide +kernel))

theorem holds0_10 : Block.ok 16 data0_10 :=
  Block.pass (b := (Block.part data1_7 1024 2721)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_7 1024 2721 (by decide +kernel))

theorem holds0_9 : Block.ok 16 data0_9 :=
  Block.pass (b := (Block.add (Block.part data1_6 2168 1577) (Block.part data1_7 0 1024))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_6 2168 1577 (by decide +kernel)) (Block.ok.part holds1_7 0 1024 (by decide +kernel)))

theorem holds0_8 : Block.ok 16 data0_8 :=
  Block.pass (b := (Block.add (Block.part data1_5 3284 461) (Block.part data1_6 0 2168))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_5 3284 461 (by decide +kernel)) (Block.ok.part holds1_6 0 2168 (by decide +kernel)))

theorem holds0_7 : Block.ok 16 data0_7 :=
  Block.pass (b := (Block.part data1_5 709 2575)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_5 709 2575 (by decide +kernel))

theorem holds0_6 : Block.ok 16 data0_6 :=
  Block.pass (b := (Block.add (Block.part data1_4 1932 1812) (Block.part data1_5 0 709))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_4 1932 1812 (by decide +kernel)) (Block.ok.part holds1_5 0 709 (by decide +kernel)))

theorem holds0_5 : Block.ok 16 data0_5 :=
  Block.pass (b := (Block.add (Block.part data1_3 3169 576) (Block.part data1_4 0 1932))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_3 3169 576 (by decide +kernel)) (Block.ok.part holds1_4 0 1932 (by decide +kernel)))

theorem holds0_4 : Block.ok 16 data0_4 :=
  Block.pass (b := (Block.part data1_3 551 2618)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_3 551 2618 (by decide +kernel))

theorem holds0_3 : Block.ok 16 data0_3 :=
  Block.pass (b := (Block.add (Block.part data1_2 1384 2361) (Block.part data1_3 0 551))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_2 1384 2361 (by decide +kernel)) (Block.ok.part holds1_3 0 551 (by decide +kernel)))

theorem holds0_2 : Block.ok 16 data0_2 :=
  Block.pass (b := (Block.add (Block.part data1_1 2255 1490) (Block.part data1_2 0 1384))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_1 2255 1490 (by decide +kernel)) (Block.ok.part holds1_2 0 1384 (by decide +kernel)))

theorem holds0_1 : Block.ok 16 data0_1 :=
  Block.pass (b := (Block.add (Block.part data1_0 3028 716) (Block.part data1_1 0 2255))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds1_0 3028 716 (by decide +kernel)) (Block.ok.part holds1_1 0 2255 (by decide +kernel)))

theorem holds0_0 : Block.ok 16 data0_0 :=
  Block.pass (b := (Block.part data1_0 0 3028)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds1_0 0 3028 (by decide +kernel))
