module

public import PeakReview.Proofs.Edge20S016.Part00069

/-! Terminal root 20. The kernel checks every transition on 165,875 contracted cells. -/

@[expose] public section
noncomputable section

namespace StatePeaks.Proof.Mesh.Lanes.Edge20S016
open Mesh.Lanes

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 44000000

theorem holds12_7 : Block.ok 20 data12_7 :=
  Block.pass (b := (Block.add (Block.part data13_9 1459 2484) (Block.part data13_10 0 2657))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_9 1459 2484 (by decide +kernel)) (Block.ok.part holds13_10 0 2657 (by decide +kernel)))

theorem holds12_6 : Block.ok 20 data12_6 :=
  Block.pass (b := (Block.add (Block.part data13_8 297 3646) (Block.part data13_9 0 1459))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_8 297 3646 (by decide +kernel)) (Block.ok.part holds13_9 0 1459 (by decide +kernel)))

theorem holds12_5 : Block.ok 20 data12_5 :=
  Block.pass (b := (Block.add (Block.part data13_6 3152 791) (Block.add data13_7 (Block.part data13_8 0 297)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_6 3152 791 (by decide +kernel)) (Block.ok.add holds13_7 (Block.ok.part holds13_8 0 297 (by decide +kernel))))

theorem holds12_4 : Block.ok 20 data12_4 :=
  Block.pass (b := (Block.add (Block.part data13_5 1854 2089) (Block.part data13_6 0 3152))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_5 1854 2089 (by decide +kernel)) (Block.ok.part holds13_6 0 3152 (by decide +kernel)))

theorem holds12_3 : Block.ok 20 data12_3 :=
  Block.pass (b := (Block.add (Block.part data13_4 373 3570) (Block.part data13_5 0 1854))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_4 373 3570 (by decide +kernel)) (Block.ok.part holds13_5 0 1854 (by decide +kernel)))

theorem holds12_2 : Block.ok 20 data12_2 :=
  Block.pass (b := (Block.add (Block.part data13_2 2875 1068) (Block.add data13_3 (Block.part data13_4 0 373)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_2 2875 1068 (by decide +kernel)) (Block.ok.add holds13_3 (Block.ok.part holds13_4 0 373 (by decide +kernel))))

theorem holds12_1 : Block.ok 20 data12_1 :=
  Block.pass (b := (Block.add (Block.part data13_1 1384 2559) (Block.part data13_2 0 2875))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds13_1 1384 2559 (by decide +kernel)) (Block.ok.part holds13_2 0 2875 (by decide +kernel)))

theorem holds12_0 : Block.ok 20 data12_0 :=
  Block.pass (b := (Block.add data13_0 (Block.part data13_1 0 1384))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds13_0 (Block.ok.part holds13_1 0 1384 (by decide +kernel)))

theorem holds11_22 : Block.ok 20 data11_22 :=
  Block.pass (b := (Block.part data12_24 361 3605)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.part holds12_24 361 3605 (by decide +kernel))

theorem holds11_21 : Block.ok 20 data11_21 :=
  Block.pass (b := (Block.add (Block.part data12_23 403 3562) (Block.part data12_24 0 361))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_23 403 3562 (by decide +kernel)) (Block.ok.part holds12_24 0 361 (by decide +kernel)))

theorem holds11_20 : Block.ok 20 data11_20 :=
  Block.pass (b := (Block.add (Block.part data12_22 368 3597) (Block.part data12_23 0 403))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_22 368 3597 (by decide +kernel)) (Block.ok.part holds12_23 0 403 (by decide +kernel)))

theorem holds11_19 : Block.ok 20 data11_19 :=
  Block.pass (b := (Block.add (Block.part data12_21 228 3737) (Block.part data12_22 0 368))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_21 228 3737 (by decide +kernel)) (Block.ok.part holds12_22 0 368 (by decide +kernel)))

theorem holds11_18 : Block.ok 20 data11_18 :=
  Block.pass (b := (Block.add (Block.part data12_20 24 3941) (Block.part data12_21 0 228))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_20 24 3941 (by decide +kernel)) (Block.ok.part holds12_21 0 228 (by decide +kernel)))

theorem holds11_17 : Block.ok 20 data11_17 :=
  Block.pass (b := (Block.add (Block.part data12_18 3788 177) (Block.add data12_19 (Block.part data12_20 0 24)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_18 3788 177 (by decide +kernel)) (Block.ok.add holds12_19 (Block.ok.part holds12_20 0 24 (by decide +kernel))))

theorem holds11_16 : Block.ok 20 data11_16 :=
  Block.pass (b := (Block.add (Block.part data12_17 3604 361) (Block.part data12_18 0 3788))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_17 3604 361 (by decide +kernel)) (Block.ok.part holds12_18 0 3788 (by decide +kernel)))

theorem holds11_15 : Block.ok 20 data11_15 :=
  Block.pass (b := (Block.add (Block.part data12_16 3305 661) (Block.part data12_17 0 3604))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_16 3305 661 (by decide +kernel)) (Block.ok.part holds12_17 0 3604 (by decide +kernel)))

theorem holds11_14 : Block.ok 20 data11_14 :=
  Block.pass (b := (Block.add (Block.part data12_15 3069 896) (Block.part data12_16 0 3305))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_15 3069 896 (by decide +kernel)) (Block.ok.part holds12_16 0 3305 (by decide +kernel)))

theorem holds11_13 : Block.ok 20 data11_13 :=
  Block.pass (b := (Block.add (Block.part data12_14 2948 1017) (Block.part data12_15 0 3069))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_14 2948 1017 (by decide +kernel)) (Block.ok.part holds12_15 0 3069 (by decide +kernel)))

theorem holds11_12 : Block.ok 20 data11_12 :=
  Block.pass (b := (Block.add (Block.part data12_13 2824 1141) (Block.part data12_14 0 2948))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_13 2824 1141 (by decide +kernel)) (Block.ok.part holds12_14 0 2948 (by decide +kernel)))

theorem holds11_11 : Block.ok 20 data11_11 :=
  Block.pass (b := (Block.add (Block.part data12_12 2533 1432) (Block.part data12_13 0 2824))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_12 2533 1432 (by decide +kernel)) (Block.ok.part holds12_13 0 2824 (by decide +kernel)))

theorem holds11_10 : Block.ok 20 data11_10 :=
  Block.pass (b := (Block.add (Block.part data12_11 2233 1732) (Block.part data12_12 0 2533))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_11 2233 1732 (by decide +kernel)) (Block.ok.part holds12_12 0 2533 (by decide +kernel)))

theorem holds11_9 : Block.ok 20 data11_9 :=
  Block.pass (b := (Block.add (Block.part data12_10 2040 1925) (Block.part data12_11 0 2233))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_10 2040 1925 (by decide +kernel)) (Block.ok.part holds12_11 0 2233 (by decide +kernel)))

theorem holds11_8 : Block.ok 20 data11_8 :=
  Block.pass (b := (Block.add (Block.part data12_9 1826 2139) (Block.part data12_10 0 2040))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_9 1826 2139 (by decide +kernel)) (Block.ok.part holds12_10 0 2040 (by decide +kernel)))

theorem holds11_7 : Block.ok 20 data11_7 :=
  Block.pass (b := (Block.add (Block.part data12_8 1472 2494) (Block.part data12_9 0 1826))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_8 1472 2494 (by decide +kernel)) (Block.ok.part holds12_9 0 1826 (by decide +kernel)))

theorem holds11_6 : Block.ok 20 data11_6 :=
  Block.pass (b := (Block.add (Block.part data12_7 1022 2943) (Block.part data12_8 0 1472))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_7 1022 2943 (by decide +kernel)) (Block.ok.part holds12_8 0 1472 (by decide +kernel)))

theorem holds11_5 : Block.ok 20 data11_5 :=
  Block.pass (b := (Block.add (Block.part data12_6 359 3606) (Block.part data12_7 0 1022))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_6 359 3606 (by decide +kernel)) (Block.ok.part holds12_7 0 1022 (by decide +kernel)))

theorem holds11_4 : Block.ok 20 data11_4 :=
  Block.pass (b := (Block.add (Block.part data12_4 3622 343) (Block.add data12_5 (Block.part data12_6 0 359)))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_4 3622 343 (by decide +kernel)) (Block.ok.add holds12_5 (Block.ok.part holds12_6 0 359 (by decide +kernel))))

theorem holds11_3 : Block.ok 20 data11_3 :=
  Block.pass (b := (Block.add (Block.part data12_3 2841 1124) (Block.part data12_4 0 3622))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_3 2841 1124 (by decide +kernel)) (Block.ok.part holds12_4 0 3622 (by decide +kernel)))

theorem holds11_2 : Block.ok 20 data11_2 :=
  Block.pass (b := (Block.add (Block.part data12_2 1879 2086) (Block.part data12_3 0 2841))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_2 1879 2086 (by decide +kernel)) (Block.ok.part holds12_3 0 2841 (by decide +kernel)))

theorem holds11_1 : Block.ok 20 data11_1 :=
  Block.pass (b := (Block.add (Block.part data12_1 1008 2957) (Block.part data12_2 0 1879))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds12_1 1008 2957 (by decide +kernel)) (Block.ok.part holds12_2 0 1879 (by decide +kernel)))

theorem holds11_0 : Block.ok 20 data11_0 :=
  Block.pass (b := (Block.add data12_0 (Block.part data12_1 0 1008))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add holds12_0 (Block.ok.part holds12_1 0 1008 (by decide +kernel)))

theorem holds10_21 : Block.ok 20 data10_21 :=
  Block.pass (b := (Block.add (Block.part data11_21 3903 50) data11_22)) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_21 3903 50 (by decide +kernel)) holds11_22)

theorem holds10_20 : Block.ok 20 data10_20 :=
  Block.pass (b := (Block.add (Block.part data11_20 3841 111) (Block.part data11_21 0 3903))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_20 3841 111 (by decide +kernel)) (Block.ok.part holds11_21 0 3903 (by decide +kernel)))

theorem holds10_19 : Block.ok 20 data10_19 :=
  Block.pass (b := (Block.add (Block.part data11_19 3855 98) (Block.part data11_20 0 3841))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_19 3855 98 (by decide +kernel)) (Block.ok.part holds11_20 0 3841 (by decide +kernel)))

theorem holds10_18 : Block.ok 20 data10_18 :=
  Block.pass (b := (Block.add (Block.part data11_18 3851 102) (Block.part data11_19 0 3855))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_18 3851 102 (by decide +kernel)) (Block.ok.part holds11_19 0 3855 (by decide +kernel)))

theorem holds10_17 : Block.ok 20 data10_17 :=
  Block.pass (b := (Block.add (Block.part data11_17 3698 254) (Block.part data11_18 0 3851))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_17 3698 254 (by decide +kernel)) (Block.ok.part holds11_18 0 3851 (by decide +kernel)))

theorem holds10_16 : Block.ok 20 data10_16 :=
  Block.pass (b := (Block.add (Block.part data11_16 3475 478) (Block.part data11_17 0 3698))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_16 3475 478 (by decide +kernel)) (Block.ok.part holds11_17 0 3698 (by decide +kernel)))

theorem holds10_15 : Block.ok 20 data10_15 :=
  Block.pass (b := (Block.add (Block.part data11_15 3198 755) (Block.part data11_16 0 3475))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_15 3198 755 (by decide +kernel)) (Block.ok.part holds11_16 0 3475 (by decide +kernel)))

theorem holds10_14 : Block.ok 20 data10_14 :=
  Block.pass (b := (Block.add (Block.part data11_14 3194 758) (Block.part data11_15 0 3198))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_14 3194 758 (by decide +kernel)) (Block.ok.part holds11_15 0 3198 (by decide +kernel)))

theorem holds10_13 : Block.ok 20 data10_13 :=
  Block.pass (b := (Block.add (Block.part data11_13 3116 837) (Block.part data11_14 0 3194))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_13 3116 837 (by decide +kernel)) (Block.ok.part holds11_14 0 3194 (by decide +kernel)))

theorem holds10_12 : Block.ok 20 data10_12 :=
  Block.pass (b := (Block.add (Block.part data11_12 3138 815) (Block.part data11_13 0 3116))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_12 3138 815 (by decide +kernel)) (Block.ok.part holds11_13 0 3116 (by decide +kernel)))

theorem holds10_11 : Block.ok 20 data10_11 :=
  Block.pass (b := (Block.add (Block.part data11_11 3230 722) (Block.part data11_12 0 3138))) (pressureRule 20 domain) domain
    (by decide +kernel)
    (Block.ok.add (Block.ok.part holds11_11 3230 722 (by decide +kernel)) (Block.ok.part holds11_12 0 3138 (by decide +kernel)))
