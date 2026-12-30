module

public import PeakReview.Proofs.Edge16S063.Part00006

/-! Terminal root 16. The kernel checks every transition on 158,649 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge16S063
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds16_6 : Block.ok 16 data16_6 :=
  Block.pass (b := (Block.add (Block.part data17_5 3676 119) (Block.part data17_6 0 3770))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_5 3676 119 (by decide +kernel)) (Block.ok.part holds17_6 0 3770 (by decide +kernel)))

theorem holds16_5 : Block.ok 16 data16_5 :=
  Block.pass (b := (Block.add (Block.part data17_4 3642 153) (Block.part data17_5 0 3676))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_4 3642 153 (by decide +kernel)) (Block.ok.part holds17_5 0 3676 (by decide +kernel)))

theorem holds16_4 : Block.ok 16 data16_4 :=
  Block.pass (b := (Block.add (Block.part data17_3 3523 271) (Block.part data17_4 0 3642))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_3 3523 271 (by decide +kernel)) (Block.ok.part holds17_4 0 3642 (by decide +kernel)))

theorem holds16_3 : Block.ok 16 data16_3 :=
  Block.pass (b := (Block.add (Block.part data17_2 3445 350) (Block.part data17_3 0 3523))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_2 3445 350 (by decide +kernel)) (Block.ok.part holds17_3 0 3523 (by decide +kernel)))

theorem holds16_2 : Block.ok 16 data16_2 :=
  Block.pass (b := (Block.add (Block.part data17_1 3460 335) (Block.part data17_2 0 3445))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_1 3460 335 (by decide +kernel)) (Block.ok.part holds17_2 0 3445 (by decide +kernel)))

theorem holds16_1 : Block.ok 16 data16_1 :=
  Block.pass (b := (Block.add (Block.part data17_0 3490 304) (Block.part data17_1 0 3460))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds17_0 3490 304 (by decide +kernel)) (Block.ok.part holds17_1 0 3460 (by decide +kernel)))

theorem holds16_0 : Block.ok 16 data16_0 :=
  Block.pass (b := (Block.part data17_0 0 3490)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds17_0 0 3490 (by decide +kernel))

theorem holds15_7 : Block.ok 16 data15_7 :=
  Block.pass (b := (Block.add (Block.part data16_7 3381 228) data16_8)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_7 3381 228 (by decide +kernel)) holds16_8)

theorem holds15_6 : Block.ok 16 data15_6 :=
  Block.pass (b := (Block.add (Block.part data16_6 2950 659) (Block.part data16_7 0 3381))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_6 2950 659 (by decide +kernel)) (Block.ok.part holds16_7 0 3381 (by decide +kernel)))

theorem holds15_5 : Block.ok 16 data15_5 :=
  Block.pass (b := (Block.add (Block.part data16_5 2410 1200) (Block.part data16_6 0 2950))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_5 2410 1200 (by decide +kernel)) (Block.ok.part holds16_6 0 2950 (by decide +kernel)))

theorem holds15_4 : Block.ok 16 data15_4 :=
  Block.pass (b := (Block.add (Block.part data16_4 1943 1666) (Block.part data16_5 0 2410))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_4 1943 1666 (by decide +kernel)) (Block.ok.part holds16_5 0 2410 (by decide +kernel)))

theorem holds15_3 : Block.ok 16 data15_3 :=
  Block.pass (b := (Block.add (Block.part data16_3 1481 2128) (Block.part data16_4 0 1943))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_3 1481 2128 (by decide +kernel)) (Block.ok.part holds16_4 0 1943 (by decide +kernel)))

theorem holds15_2 : Block.ok 16 data15_2 :=
  Block.pass (b := (Block.add (Block.part data16_2 1026 2584) (Block.part data16_3 0 1481))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_2 1026 2584 (by decide +kernel)) (Block.ok.part holds16_3 0 1481 (by decide +kernel)))

theorem holds15_1 : Block.ok 16 data15_1 :=
  Block.pass (b := (Block.add (Block.part data16_1 503 3106) (Block.part data16_2 0 1026))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds16_1 503 3106 (by decide +kernel)) (Block.ok.part holds16_2 0 1026 (by decide +kernel)))

theorem holds15_0 : Block.ok 16 data15_0 :=
  Block.pass (b := (Block.add data16_0 (Block.part data16_1 0 503))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds16_0 (Block.ok.part holds16_1 0 503 (by decide +kernel)))

theorem holds14_5 : Block.ok 16 data14_5 :=
  Block.pass (b := (Block.add (Block.part data15_6 2455 1131) data15_7)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_6 2455 1131 (by decide +kernel)) holds15_7)

theorem holds14_4 : Block.ok 16 data14_4 :=
  Block.pass (b := (Block.add (Block.part data15_5 1274 2312) (Block.part data15_6 0 2455))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_5 1274 2312 (by decide +kernel)) (Block.ok.part holds15_6 0 2455 (by decide +kernel)))

theorem holds14_3 : Block.ok 16 data14_3 :=
  Block.pass (b := (Block.add (Block.part data15_4 95 3490) (Block.part data15_5 0 1274))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_4 95 3490 (by decide +kernel)) (Block.ok.part holds15_5 0 1274 (by decide +kernel)))

theorem holds14_2 : Block.ok 16 data14_2 :=
  Block.pass (b := (Block.add (Block.part data15_2 2376 1210) (Block.add data15_3 (Block.part data15_4 0 95)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_2 2376 1210 (by decide +kernel)) (Block.ok.add holds15_3 (Block.ok.part holds15_4 0 95 (by decide +kernel))))

theorem holds14_1 : Block.ok 16 data14_1 :=
  Block.pass (b := (Block.add (Block.part data15_1 1227 2359) (Block.part data15_2 0 2376))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds15_1 1227 2359 (by decide +kernel)) (Block.ok.part holds15_2 0 2376 (by decide +kernel)))

theorem holds14_0 : Block.ok 16 data14_0 :=
  Block.pass (b := (Block.add data15_0 (Block.part data15_1 0 1227))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds15_0 (Block.ok.part holds15_1 0 1227 (by decide +kernel)))

theorem holds13_5 : Block.ok 16 data13_5 :=
  Block.pass (b := (Block.part data14_5 123 3897)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds14_5 123 3897 (by decide +kernel))

theorem holds13_4 : Block.ok 16 data13_4 :=
  Block.pass (b := (Block.add (Block.part data14_4 199 3820) (Block.part data14_5 0 123))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_4 199 3820 (by decide +kernel)) (Block.ok.part holds14_5 0 123 (by decide +kernel)))

theorem holds13_3 : Block.ok 16 data13_3 :=
  Block.pass (b := (Block.add (Block.part data14_3 164 3856) (Block.part data14_4 0 199))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_3 164 3856 (by decide +kernel)) (Block.ok.part holds14_4 0 199 (by decide +kernel)))

theorem holds13_2 : Block.ok 16 data13_2 :=
  Block.pass (b := (Block.add (Block.part data14_2 210 3809) (Block.part data14_3 0 164))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_2 210 3809 (by decide +kernel)) (Block.ok.part holds14_3 0 164 (by decide +kernel)))

theorem holds13_1 : Block.ok 16 data13_1 :=
  Block.pass (b := (Block.add (Block.part data14_1 182 3838) (Block.part data14_2 0 210))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds14_1 182 3838 (by decide +kernel)) (Block.ok.part holds14_2 0 210 (by decide +kernel)))

theorem holds13_0 : Block.ok 16 data13_0 :=
  Block.pass (b := (Block.add data14_0 (Block.part data14_1 0 182))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add holds14_0 (Block.ok.part holds14_1 0 182 (by decide +kernel)))

theorem holds12_5 : Block.ok 16 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_4 3563 129) data13_5)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 3563 129 (by decide +kernel)) holds13_5)

theorem holds12_4 : Block.ok 16 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_3 3457 236) (Block.part data13_4 0 3563))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_3 3457 236 (by decide +kernel)) (Block.ok.part holds13_4 0 3563 (by decide +kernel)))

theorem holds12_3 : Block.ok 16 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_2 3365 327) (Block.part data13_3 0 3457))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 3365 327 (by decide +kernel)) (Block.ok.part holds13_3 0 3457 (by decide +kernel)))

theorem holds12_2 : Block.ok 16 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_1 3213 480) (Block.part data13_2 0 3365))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 3213 480 (by decide +kernel)) (Block.ok.part holds13_2 0 3365 (by decide +kernel)))

theorem holds12_1 : Block.ok 16 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_0 3392 300) (Block.part data13_1 0 3213))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_0 3392 300 (by decide +kernel)) (Block.ok.part holds13_1 0 3213 (by decide +kernel)))

theorem holds12_0 : Block.ok 16 data12_0 :=
  Block.pass (b := (Block.part data13_0 0 3392)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds13_0 0 3392 (by decide +kernel))

theorem holds11_5 : Block.ok 16 data11_5 :=
  Block.pass (b := (Block.part data12_5 11 3722)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_5 11 3722 (by decide +kernel))

theorem holds11_4 : Block.ok 16 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 6 3727) (Block.part data12_5 0 11))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 6 3727 (by decide +kernel)) (Block.ok.part holds12_5 0 11 (by decide +kernel)))

theorem holds11_3 : Block.ok 16 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_2 3626 107) (Block.add data12_3 (Block.part data12_4 0 6)))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 3626 107 (by decide +kernel)) (Block.ok.add holds12_3 (Block.ok.part holds12_4 0 6 (by decide +kernel))))

theorem holds11_2 : Block.ok 16 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_1 3557 176) (Block.part data12_2 0 3626))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 3557 176 (by decide +kernel)) (Block.ok.part holds12_2 0 3626 (by decide +kernel)))

theorem holds11_1 : Block.ok 16 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_0 3624 108) (Block.part data12_1 0 3557))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_0 3624 108 (by decide +kernel)) (Block.ok.part holds12_1 0 3557 (by decide +kernel)))

theorem holds11_0 : Block.ok 16 data11_0 :=
  Block.pass (b := (Block.part data12_0 0 3624)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_0 0 3624 (by decide +kernel))

theorem holds10_5 : Block.ok 16 data10_5 :=
  Block.pass (b := (Block.part data11_5 192 3813)) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.part holds11_5 192 3813 (by decide +kernel))

theorem holds10_4 : Block.ok 16 data10_4 :=
  Block.pass (b := (Block.add (Block.part data11_4 279 3725) (Block.part data11_5 0 192))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_4 279 3725 (by decide +kernel)) (Block.ok.part holds11_5 0 192 (by decide +kernel)))

theorem holds10_3 : Block.ok 16 data10_3 :=
  Block.pass (b := (Block.add (Block.part data11_3 286 3719) (Block.part data11_4 0 279))) (pressureRule 16 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_3 286 3719 (by decide +kernel)) (Block.ok.part holds11_4 0 279 (by decide +kernel)))
